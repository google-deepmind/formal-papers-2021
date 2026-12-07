# $\varepsilon$-Isometric Dimension Reduction for Incompressible Subsets of $\ell_p$ (`arXiv:2109.06602v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandros Eskenazis, *"$\varepsilon$-Isometric Dimension Reduction for Incompressible Subsets of $\ell_p$"*, `arXiv:2109.06602v3` (`arXiv:2109.06602`, *Discrete & Computational Geometry*, 2023).

## Formalization Notes

Source: Alexandros Eskenazis, *"$\varepsilon$-Isometric Dimension Reduction for Incompressible Subsets of $\ell_p$"*, `arXiv:2109.06602v3` (`arXiv:2109.06602`; *Discrete & Computational Geometry*, 2023, DOI: https://doi.org/10.1007/s00454-023-00587-w; `quasi-dimension.tex`).

During formalization under standard Lean axioms, three statement discrepancies were identified in Section 2.3. Each item below cites the compiled TeX location, links the corresponding counterexample proved on canonical `MeasureTheory.Lp` probability spaces in `Papers/arxiv_2109_06602/ErrataDisproofs.lean`, and records the adjusted formulations proved in `Papers/arxiv_2109_06602/MaureyFactorization.lean`.

---

### 1. Identically Zero Families in Maurey Change-of-Density (Proposition 11)

- **Source location**: `quasi-dimension.tex`, lines 393–398, Proposition 11 (and formula Eq. (45), line 403).
- **Source statement**: For a probability space $(\Omega, \mu)$, $n \in \mathbb{N}$, $p \in (0, \infty)$, and arbitrary points $x_1, \ldots, x_n \in L_p(\mu)$, there exists a nonnegative density $f : \Omega \to \mathbb{R}_+$ supported on $\mathrm{supp}(\max_i \lvert x_i \rvert)$ such that $\mathrm{d}\nu / \mathrm{d}\mu = f$ defines a probability measure $\nu$ on $\Omega$ satisfying $\max_i \lVert x_i f^{-1/p} \rVert_{L_\infty(\nu)} \le \lVert \max_i \lvert x_i \rvert \rVert_{L_p(\mu)}$.
- **Note**: When $x_1 = \cdots = x_n = 0$ in $L_p(\mu)$, the support $\{ \omega \in \Omega : \max_i \lvert x_i(\omega) \rvert \neq 0 \}$ has $\mu$-measure zero (and is empty when representatives vanish everywhere), so every nonnegative measurable function $f$ supported on $\mathrm{supp}(\max_i \lvert x_i \rvert)$ satisfies $\nu(\Omega) = \int_\Omega f \, \mathrm{d}\mu = 0 \neq 1$, and $\nu$ cannot be a probability measure (correspondingly, the denominator $\int_\Omega \max_i \lvert x_i \rvert^p \, \mathrm{d}\mu$ in Eq. (45) vanishes).
- **Counterexample**: `Papers.arxiv_2109_06602.exists_counterexample_maurey_factorization_literal` (`Papers/arxiv_2109_06602/ErrataDisproofs.lean`) constructs the nontrivial uniform 2-point probability space $(\Omega, \mu) = (\mathrm{Fin}\,2, \mu_{\mathrm{unif}})$ with $n = 2$, $p = 2$, and $x_1 = x_2 = 0 \in L_2(\mu_{\mathrm{unif}})$ (satisfying `IsIncompressible 1 x`), proving no measurable density $f$ supported on $\{ \omega \mid \exists i, x_i(\omega) \neq 0 \}$ makes $\mu_{\mathrm{unif}}.\mathrm{withDensity}(f)$ a probability measure.
- **Formalization**: `Papers.arxiv_2109_06602.exists_maurey_factorization` (`Papers/arxiv_2109_06602/MaureyFactorization.lean`) adds the sharp non-degeneracy hypothesis `∃ i, x i ≠ 0` (equivalently `0 < incompressibility x` via `incompressibility_pos_iff_exists_ne_zero`). In the main theorem `Papers.arxiv_2109_06602.exists_lp_epsIsometric_of_isIncompressible` (Theorem 2), the identically zero case `incompressibility x = 0` is handled directly via `restrict_maureySupport_eq_zero_of_incompressibility_eq_zero` without extra hypotheses on Theorem 2.

---

### 2. Cell-Measure Normalization in the Linear Operator Formula (Remark 12, Eq. (47))

- **Source location**: `quasi-dimension.tex`, lines 418–424, Remark 12, Eq. (47) (line 421).
- **Source statement**: After applying the Maurey isometry $T : L_p(V, \mu) \to L_p(\Omega, \nu)$, Remark 12 defines the cell-averaging operator $S : L_p(\Omega, \nu) \to \ell_p^d$ in Eq. (47) by
  $$S z = \frac{1}{d^{1/p}} \left( \frac{1}{\mu(S_1)} \int_{S_1} z \, \mathrm{d}\nu, \ldots, \frac{1}{\mu(S_d)} \int_{S_d} z \, \mathrm{d}\nu \right),$$
  dividing the $\nu$-integral on $S_s$ by $\mu(S_s)$ rather than $\nu(S_s)$.
- **Note**: In Proposition 7 applied to the reweighted probability space $(\Omega, \nu)$ and bounded functions $z_i = T x_i \in L_p(\nu)$, the piecewise-constant value $a(i, k_s)$ on cell $S_s$ is recovered by averaging with respect to $\nu$, i.e. $\frac{1}{\nu(S_s)} \int_{S_s} z \, \mathrm{d}\nu$. Dividing by $\mu(S_s)$ rescales each coordinate by $\nu(S_s) / \mu(S_s)$, which fails the bilateral $\varepsilon$-isometry bound Eq. (6) whenever the family forces a non-uniform Maurey density $f$.
- **Counterexample**: `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_mu_denom` (`Papers/arxiv_2109_06602/ErrataDisproofs.lean`) constructs the uniform 2-point probability space $(\mathrm{Fin}\,2, \mu_{\mathrm{unif}})$ with $p = 2$, $n = 3$, $K = \sqrt{101/2}$, $\varepsilon = 1/4$, and $x = ((0,0), (1,10), (1,0)) \in L_2(\mu_{\mathrm{unif}})^3$, proving that for *every* nonnegative measurable density $f$ making $\nu = f\,\mathrm{d}\mu_{\mathrm{unif}}$ a probability measure with $\max_i \lVert x_i / \sqrt{f} \rVert_{L_\infty(\nu)} \le K$, *every* $d \in \mathbb{N}$, and *every* family $S_1, \ldots, S_d$ with $\mu_{\mathrm{unif}}(S_s) > 0$ (even without pairwise disjointness), the operator using $\mu_{\mathrm{unif}}(S_s)^{-1}$ fails the bilateral bound Eq. (6).
- **Formalization**: `Papers.arxiv_2109_06602.cellAvgOp` (`Papers/arxiv_2109_06602/BoundedReduction.lean`) normalizes each coordinate by `(ν.real (S s))⁻¹ * ∫ ω in S s, z ω ∂ν`, and `Papers.arxiv_2109_06602.exists_maurey_linear_factorization` (`Papers/arxiv_2109_06602/MaureyFactorization.lean`) proves the linear factorization $L = S \circ T \circ \mathrm{restrict}_V : L_p(\mu) \to \ell_p^d$ with $\nu(S_s) > 0$.

---

### 3. Sampling With Replacement vs. Pairwise Disjointness of Cells (Remark 12)

- **Source location**: `quasi-dimension.tex`, line 419, Remark 12.
- **Source statement**: Remark 12 states that the cells $S_1, \ldots, S_d \subseteq \Omega$ defining the linear map $S : L_p(\Omega, \nu) \to \ell_p^d$ can be chosen to be pairwise disjoint measurable subsets of positive measure.
- **Note**: In the proof of Proposition 7 (lines 295–306), Maurey's empirical method samples $d$ indices $k_1, \ldots, k_d \in \{1, \ldots, m\}$ *with replacement* from the partition $\{A_1, \ldots, A_m\}$ according to cell probabilities $\nu(A_k)$, so the selected cells $S_s = A_{k_s}$ repeat high-probability atoms in proportion to $\nu(A_k)$. On a purely atomic probability space with unequal atom weights, any pairwise disjoint family of positive-measure cells has at most as many cells as atoms and assigns equal weight $1/d$ to each selected cell, which cannot approximate skewed $\nu$-weights for small $\varepsilon$.
- **Counterexample**: `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_disjoint` (`Papers/arxiv_2109_06602/ErrataDisproofs.lean`) constructs the 2-atom skewed probability space $\mu_{\mathrm{skew}} = \frac{7}{10}\delta_0 + \frac{3}{10}\delta_1$ on $\mathrm{Fin}\,2$ with $p = 2$, $n = 3$, $K = 1$, $\varepsilon = 1/20$, and $x = ((0,0), (1,0), (0,1)) \in L_2(\mu_{\mathrm{skew}})^3$. Here the unique admissible Maurey density is $f \equiv 1$ ($\nu = \mu_{\mathrm{skew}}$), and for *every* $d \in \mathbb{N}$ and *every* pairwise disjoint family $S_1, \ldots, S_d$ with $\nu(S_s) > 0$, even with the corrected $\nu(S_s)^{-1}$ normalization, the bilateral bound Eq. (6) fails.
- **Formalization**: `Papers.arxiv_2109_06602.exists_cellAvg_lp_epsIsometric` (`Papers/arxiv_2109_06602/BoundedReduction.lean`) and `Papers.arxiv_2109_06602.exists_maurey_linear_factorization` (`Papers/arxiv_2109_06602/MaureyFactorization.lean`) drop the pairwise-disjointness constraint on $S : \mathrm{Fin}\,d \to \mathrm{Set}\,\Omega$, retaining measurability and $0 < \nu(S_s)$ for every $s : \mathrm{Fin}\,d$ while preserving full linearity of $S \circ T \circ \mathrm{restrict}_V$.

## Source & Attribution

- **Title**: *$\varepsilon$-Isometric Dimension Reduction for Incompressible Subsets of $\ell_p$*
- **Author(s)**: Alexandros Eskenazis
- **Copyright**: Copyright © 2023 Alexandros Eskenazis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06602 (`arXiv:2109.06602`, staged TeX version `arXiv:2109.06602v3`); DOI: https://doi.org/10.1007/s00454-023-00587-w; *Discrete & Computational Geometry*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, proof argument, and quantitative remark in `quasi-dimension.tex` (`arXiv:2109.06602v3`) is formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external `megatheorem` axioms and **zero** open-conjecture hypotheses:

- All classical prerequisites used in the paper's proofs — $2$-uniform smoothness of $\ell_q^d$ ($q \ge 2$) and Ivanov's deterministic greedy Maurey approximation in $\ell_q^d$ and $\ell_\infty^N$, Schechtman–Zinn subgaussian concentration for the $\ell_\infty^n$-norm on the Euclidean sphere, and Haar orthogonal-group averaging — are proved from first principles under standard Lean axioms in `PaperLib/`.
- Three minor statement discrepancies in Section 2.3 (Proposition 11 for the identically zero family, and Remark 12 / Eq. (47) regarding $\nu(S_s)$ vs. $\mu(S_s)$ normalization and sampling cells with replacement) are documented with counterexamples on canonical `MeasureTheory.Lp` probability spaces and adjusted formulations; see `## Formalization Notes`.
- Open problems (Question 1 on bi-Lipschitz dimension reduction in $\ell_p$ for $p \notin \{1, 2, \infty\}$, and Question 5 on $\varepsilon$-isometric dimension reduction in $\mathbf{B}_{\ell_p}$ for $p \neq 2$) and the informal asymptotic literature discussion in Remark 10 (commenting on Ball's isometric embedding theorem and Arias-de-Reyna–Ball–Villa's random-simplex results) are non-theorem prose/open questions rather than proved claims in the paper.

---

## Module Structure

### Paper Modules (`namespace Papers.arxiv_2109_06602`)

- [`Papers/arxiv_2109_06602/EmbeddingDefs.lean`](Papers/arxiv_2109_06602/EmbeddingDefs.lean): Metric and Banach-space dimension reduction definitions (`IsBiLipschitzEmbeddingWith`, `AdmitsBiLipschitzDimReductionWith`, `AdmitsBiLipschitzDimReduction`, `IsEpsIsometricEmbedding`, `AdmitsMetricDimReduction`, `AdmitsEpsIsometricDimReduction`, `AdmitsLinearLpEpsIsometricDimReduction`), scaling reductions (Remark 3, Eqs. (11)–(12); Definition 4, Eq. (13)), incompressibility `incompressibility` / `IsIncompressible`, normalized counting measures `uniformFinMeasure` ($L_p^N$), unit-ball nesting $\mathbf{B}_{L_q^N} \subseteq \mathbf{B}_{L_p^N}$, and infinite-dimensionality of $\ell_p$.
- [`Papers/arxiv_2109_06602/BoundedReduction.lean`](Papers/arxiv_2109_06602/BoundedReduction.lean): Convex cone $\mathscr{C}_p \subseteq \ell_\infty^{\binom{n}{2}}$ of $L_p$-distance vectors (`IsLpDistVector`, `convex_isLpDistVector`, Eq. (22)), cell-averaging linear maps `cellAvgOp`, simple-function partition approximation `exists_cellPartition_lp_approx`, and $\varepsilon$-isometric dimension reduction for $L_\infty(\mu)$-bounded families in $L_p(\mu)$ (`exists_lp_epsIsometric_of_eLpNorm_top_le`, `exists_lp_epsIsometric_of_eLpNorm_top`, `exists_cellAvg_lp_epsIsometric`, `exists_greedy_cellAvg_lp_epsIsometric`, Proposition 7, Remark 8).
- [`Papers/arxiv_2109_06602/HilbertReduction.lean`](Papers/arxiv_2109_06602/HilbertReduction.lean): Expected supremum-norm bound on the Euclidean sphere (`sphere_linfty_expected_max_le`) and $\varepsilon$-isometric dimension reduction for subsets of the unit ball of any Hilbert space (`exists_hilbert_epsIsometric`, `admitsEpsIsometricDimReduction_lp_two`, Corollary 9).
- [`Papers/arxiv_2109_06602/MaureyFactorization.lean`](Papers/arxiv_2109_06602/MaureyFactorization.lean): Maurey's change-of-density factorization (`exists_maurey_factorization`, Proposition 11, Eqs. (44)–(45)), linear isometric reweighting `maureyLinearMap`, main $\varepsilon$-isometric dimension reduction theorem for $K$-incompressible subsets of $L_p(\mu)$ (`exists_lp_epsIsometric_of_isIncompressible`, `exists_lp_epsIsometric_one_of_isIncompressible`, `exists_isEpsIsometricEmbedding_finset_of_isIncompressible`, Theorem 2, Eq. (6)), linear operator realization (`exists_maurey_linear_factorization`, Remark 12, Eq. (47)), and deterministic greedy construction (`exists_greedy_maurey_lp_epsIsometric`, Corollary 13).
- [`Papers/arxiv_2109_06602/WalshImpossibility.lean`](Papers/arxiv_2109_06602/WalshImpossibility.lean): Explicit $(2^{m+1}+1)$-point Walsh–Hadamard subsets `walshSampleSet` in the unit ball of $\ell_p^{2^m}$ and $\ell_p$, and linear dimension reduction lower bounds for all $p \in (0, \infty) \setminus \{2\}$ (`no_linear_lp_embedding_walshSampleSet`, `exists_walsh_no_linear_lp_embedding`, `exists_walsh_no_linear_lp_embedding_closedBall`, `not_admitsLinearLpEpsIsometricDimReduction`, Theorem 6).
- [`Papers/arxiv_2109_06602/ErrataDisproofs.lean`](Papers/arxiv_2109_06602/ErrataDisproofs.lean): Counterexamples establishing the three statement discrepancies recorded in `## Formalization Notes` (`exists_counterexample_maurey_factorization_literal`, `exists_counterexample_remark_mapislinear_mu_denom`, `exists_counterexample_remark_mapislinear_disjoint`).

### Reusable Background Modules (`PaperLib/`)

- [`PaperLib/Analysis/Normed/GreedyMaurey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Normed/GreedyMaurey.lean): 2-uniform smoothness inequality on $\ell_q^d$ ($q \ge 2$) and Ivanov's deterministic greedy coordinate-selection algorithm on $\ell_q^d$ and $\ell_\infty^N$ (`PiLp.greedyPiLpAvg`, `PiLp.greedyTopIndices`, `PiLp.norm_greedyTopAvg_sub_choose_two_lt`).
- [`PaperLib/Probability/Concentration/SphereSupNorm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/SphereSupNorm.lean): Subgaussian tail bounds for standard Gaussian vectors, concentration of the $L_\infty^n$-norm under the uniform measure on the Euclidean sphere, maximal expectation bounds $\mathbb{E}[\max_i \lVert X_i \rVert_{L_\infty^n}] \le 5\sqrt{\log n}$, and Haar orthogonal-group rotation existence (`ProbabilityTheory.exists_orthogonalGroup_linfty_le`).

---

## Source-to-Lean Correspondence Summary

| Source Item (`quasi-dimension.tex`) | Lean Declaration(s) (`Papers.arxiv_2109_06602`) | Module |
|:--- |:--- |:--- |
| Sec. 1.1 Bi-Lipschitz embedding & dimension reduction (`L102–120`) | `IsBiLipschitzEmbeddingWith`, `AdmitsBiLipschitzDimReductionWith`, `AdmitsBiLipschitzDimReduction` | `EmbeddingDefs.lean` |
| Sec. 1.2 Incompressibility $\mathscr{I}(\mathscr{S})$ & Theorem 2 (`L130–148`) | `incompressibility`, `IsIncompressible`, `exists_lp_epsIsometric_of_isIncompressible`, `exists_lp_epsIsometric_one_of_isIncompressible`, `exists_isEpsIsometricEmbedding_finset_of_isIncompressible` | `EmbeddingDefs.lean`, `MaureyFactorization.lean` |
| Sec. 1.4 Scaling Remark 3 (Eqs. (11)–(12), `L166–180`) & Definition 4 (Eq. (13), `L183–195`) | `AdmitsMetricDimReduction`, `admitsBiLipschitzDimReductionWith_of_metricDimReduction`, `admitsBiLipschitzDimReduction_of_metricDimReduction`, `AdmitsEpsIsometricDimReduction`, `admitsEpsIsometricDimReduction_of_biLipschitzDimReductionWith` | `EmbeddingDefs.lean` |
| Sec. 1.5 & Sec. 3 Impossibility of linear reduction in $\mathbf{B}_{\ell_p}$, Theorem 6 (`L206–212`, `L439–470`) | `walshSampleSet`, `no_linear_lp_embedding_walshSampleSet`, `exists_walsh_no_linear_lp_embedding`, `exists_walsh_no_linear_lp_embedding_closedBall`, `not_admitsLinearLpEpsIsometricDimReduction` | `WalshImpossibility.lean` |
| Sec. 2.1 Maurey's empirical method & deterministic greedy approximation (`L223–249`) | `PiLp.greedyPiLpAvg`, `PiLp.greedyTopIndices`, `PiLp.norm_greedyTopAvg_sub_choose_two_lt` | `PaperLib/Analysis/Normed/GreedyMaurey.lean` |
| Sec. 2.2 Distance cone $\mathscr{C}_p$, Proposition 7 & Remark 8 (`L255–316`) | `IsLpDistVector`, `convex_isLpDistVector`, `cellAvgOp`, `exists_cellAvg_lp_epsIsometric`, `exists_lp_epsIsometric_of_eLpNorm_top_le`, `exists_lp_epsIsometric_of_eLpNorm_top` | `BoundedReduction.lean` |
| Sec. 2.2 Normalized counting measure $L_p^N$, sphere Claim & Corollary 9 (`L322–383`) | `uniformFinMeasure`, `closedBall_uniformFinMeasure_subset`, `sphere_linfty_expected_max_le`, `exists_hilbert_epsIsometric`, `admitsEpsIsometricDimReduction_lp_two` | `EmbeddingDefs.lean`, `HilbertReduction.lean` |
| Sec. 2.3 Maurey change-of-density, Proposition 11 (`L393–406`) | `exists_maurey_factorization`, `maureyLinearMap`, `exists_counterexample_maurey_factorization_literal` | `MaureyFactorization.lean`, `ErrataDisproofs.lean` |
| Sec. 2.3 Linear realization, Remark 12 / Eq. (47) (`L418–424`) | `exists_maurey_linear_factorization`, `exists_counterexample_remark_mapislinear_mu_denom`, `exists_counterexample_remark_mapislinear_disjoint` | `MaureyFactorization.lean`, `ErrataDisproofs.lean` |
| Sec. 2.3 Greedy algorithm, Corollary 13 (`L428–434`) | `exists_greedy_cellAvg_lp_epsIsometric`, `exists_greedy_maurey_lp_epsIsometric` | `BoundedReduction.lean`, `MaureyFactorization.lean` |
