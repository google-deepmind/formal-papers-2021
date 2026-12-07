# An Exact Test for Significance of Clusters in Binary Data (`arXiv:2109.13876`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies identified between the printed statements in `arXiv:2109.13876v2` (`main.tex`) and the proved mathematical formulas, together with compiling Lean 4 counterexamples on valid binary matrix configurations and the repaired Lean theorems in `Papers.arxiv_2109_13876`.

### 1. Upper Limit of the Feature Product in Section 2.3 (`j = m` vs. `j = k`)

- **Source locations (`arXiv:2109.13876v2`, `main.tex`)**:
  - Section 2.3, Theorem 1(2) (line 118): prints
    $$a(n, v) = \sum_{m=0}^{m=n} (-1)^{n+m} \binom{n}{m} \prod_{j=1}^{j=m} \binom{m}{n - v_j}.$$
  - Section 2.3, Theorem 2 (line 146): prints
    $$\binom{n}{i} \sum_{m=0}^{m=n-i} (-1)^{n-i+m} \binom{n-i}{m} \prod_{j=1}^{j=m} \binom{m}{n - v_j}.$$
  - Section 2.3, Corollary 3 (line 158): prints
    $$p(I = i) = \frac{\binom{n}{i} \sum_{m=0}^{m=n-i} (-1)^{n-i+m} \binom{n-i}{m} \prod_{j=1}^{j=m} \binom{m}{n - v_j}}{\prod_{j=1}^{j=k} \binom{n}{v_j}}.$$
  - Section 2.3, Theorem 6 (line 200): prints
    $$N := \sum_{m=\max\{n - v_j\}}^{m=n-i} (-1)^m \binom{n}{m} \left( (-1)^{\max\{n - v_j\}} \binom{n - m - 1}{n - \max\{n - v_j\}} + (-1)^{n - i} \binom{n - m - 1}{i - 1} \right) \prod_{j=1}^{j=m} \binom{m}{n - v_j}.$$
- **Note**:
  In all four statements, the inner product over the $k$ feature marginals $(v_1, \dots, v_k)$ is printed with upper index $j = m$ (the outer summation variable) instead of $j = k$ (the number of features). By contrast, the intermediate derivation steps in the proof of Theorem 1 (lines 130–133) explicitly write the product over $j = 1, \dots, k$ (ending with $\prod_{j=1}^{j=k} \binom{m}{n - v_j}$), whereas all nine derivation lines in the proof of Theorem 6 (lines 206–214) carry over the printed upper index $j = m$. When $m < k$, the printed product omits the factors for $j \in \{m + 1, \dots, k\}$; when $m > k$, it references out-of-range indices $v_j$ beyond the $k$-tuple $(v_1, \dots, v_k)$.
- **Compiling Lean counterexamples (`Papers/arxiv_2109_13876/FisherAndFCA.lean`)**:
  All counterexamples satisfy the paper's standing assumptions ($n > 0$, $k \ge 1$, $0 \le v_j \le n$):
  1. **Theorem 1(2)** (`erratum_theorem1_counterexample`): For $n = 2$ samples, $k = 2$ features, and column marginals $v = (1, 1)$, there are $2$ binary configurations with empty mutual intersection (`emptyInterCount 2 2 ![1, 1] = 2`), whereas the printed formula (`printedEmptyInterFormula 2 2 ![1, 1]`) evaluates to $1 - 2 + 4 = 3 \ne 2$.
  2. **Theorem 2 and Corollary 3** (`erratum_theorem2_counterexample`, `erratum_corollary3_counterexample`, and `erratum_theorem2_corollary3_noTrunc_counterexample`):
     - For $n = 3, k = 2, v = (2, 2), i = 0$, every pair of $2$-element subsets of a $3$-element set intersects, so the true configuration count and null probability are $0$. Truncating the printed product at $\min(m, k)$ gives $-1 + 3 - 12 + 9 = -1$ configurations and a negative probability $-1 / 9 < 0$.
     - Even in the regime $m \le k$ where no index exceeds $k$, taking $n = 4, k = 3, v = (3, 3, 3), i = 1$ gives $24$ configurations and $p(I = 1) = 24 / 64 = 3 / 8$, whereas the printed formula evaluates to $68$ configurations and $68 / 64 = 17 / 16 > 1$.
  3. **Theorem 6** (`erratum_theorem6_counterexample`): For $n = 4, k = 3, v = (3, 3, 3), i = 1$, every triple of $3$-element subsets of a $4$-element set has nonempty intersection, so all $\binom{4}{3}^3 = 64$ configurations satisfy $I \ge 1$ (`cdfNumerator 4 3 _ ![3, 3, 3] 1 = 64`). The printed formula (`printedCdfNumerator 4 3 _ ![3, 3, 3] 1`) evaluates to $88 \ne 64$.
- **Amended statements in Lean**:
  Replacing $\prod_{j=1}^{j=m}$ by $\prod_{j : \mathrm{Fin}\,k}$ (i.e., $\prod_{j=1}^{j=k}$) restores exact agreement across all parameters in `emptyInterCount_eq_sum` / `emptyInterCount_eq_sum_nat` (`IntersectionCounting.lean`), `card_configsWithIncidence_formula` / `card_configsWithIncidence_formula_nat` (`IntersectionCounting.lean`), `incidencePMF_formula` (`IntersectionCounting.lean`), and `theorem_cdf_count_formula` / `theorem_cdf_formula` (`ClosedFormCdf.lean`).

### 2. Missing Exponent $n$ in the Bivariate Generating Function Specialization (`main.tex:138`)

- **Source location (`arXiv:2109.13876v2`, `main.tex`)**:
  - Section 2.3, inline display after Theorem 1 (lines 136–138): defines
    $$g(s, t) := \prod_{u, j} (1 + s_u t_j)$$
    in $W \otimes_{\mathbb{Z}} T$, and writes $f(t) = g(\mathbf{1}, t)$ where $\mathbf{1} = (1, \dots, 1)$.
- **Note**:
  Because the product over $u \in \{1, \dots, n\}$ and $j \in \{1, \dots, k\}$ has $n$ identical factors $\prod_{j=1}^k (1 + t_j) = f(t)$ when $s_u = 1$, the specialization $g(\mathbf{1}, t)$ equals $f(t)^n$ rather than $f(t)$ whenever $n \ne 1$ and $k \ge 1$ (as used later in Section 2.4, line 232, where the total configuration generating function is correctly written $f(t)^n$).
- **Compiling Lean counterexample and amended identity**:
  - `erratum_bivariate_specialization_counterexample` (`Papers/arxiv_2109_13876/FisherAndFCA.lean`): at $(n, k) = (2, 1)$, specializing `bivariateGenPoly 2 1` at $s = \mathbf{1}$ yields `(1 + t₀)^2`, whose $t_0^2$ coefficient is $1 \ne 0$, whereas `featurePoly 1 = 1 + t₀` has $t_0^2$ coefficient $0$, so `featurePoly 1 ^ 2 ≠ featurePoly 1`.
  - `aeval_bivariateGenPoly` and `subst_bivariateGenPoly` (`Papers/arxiv_2109_13876/IntersectionCounting.lean`) prove the amended identity $g(\mathbf{1}, t) = f(t)^n$ for all $n, k \in \mathbb{N}$.

## Source & Attribution

- **Title**: *An exact test for significance of clusters in binary data*
- **Author(s)**: James Mathews, Cameron Crowe, Rami Vanguri, Margaret Callahan, Travis Hollmann, Saad Nadeem
- **Copyright**: Copyright © 2021 James Mathews, Cameron Crowe, Rami Vanguri, Margaret Callahan, Travis Hollmann, Saad Nadeem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.13876 (`arXiv:2109.13876v2`, submitted 2021-09-28); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, generating-function identities, enumeration theorems, probability mass and cumulative distribution formulas, incomplete beta connections, two-feature Fisher's exact test equivalence, and Formal Concept Analysis correspondences in `arXiv:2109.13876v2` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized mathematical content**:
  - **Section 2.1 (Setup)**: binary matrices $\overline{M}$, column restrictions $M$, column sums $v = (v_1, \dots, v_k)$, displaying sample sets $S$, incidence statistic $I = |S|$, and bundled signature pairs $(F, S)$.
  - **Section 2.2 (Binary matrix configurations)**: three-way correspondences between feature subsets $J \subseteq \{1, \dots, k\}$, binary rows, and multiplicity-free monomials $t_J \in \mathbb{Z}[[t_1, \dots, t_k]]$ (and symmetrically for sample subsets $U \subseteq \{1, \dots, n\}$ and $s_U \in \mathbb{Z}[[s_1, \dots, s_n]]$), bijections $(\mathscr{F}(k))^n \cong M \cong (\mathscr{S}(n))^k$, and fixed-marginal configuration counts $\prod_{j=1}^k \binom{n}{v_j}$.
  - **Section 2.3 (Incidence statistic, PMF, and CDF)**: empty-intersection generating series $a(n, v)$, combinatorial interpretation and alternating-sum formula (Theorem 1), bivariate generating polynomial $g(s, t) = \prod_{u, j}(1 + s_u t_j)$, general intersection count formula (Theorem 2), uniform fixed-marginal null probability distribution (Corollary 3), binomial product and alternating-sum lemmas (Lemmas 4 and 5), and the $O(n)$ closed-form upper-tail CDF formula (Theorem 6), with the inner product upper index repaired from $j = m$ to $j = k$ as documented in `## Formalization Notes`.
  - **Section 2.4 (CDF generating function and incomplete beta function)**: cumulative configuration generating series, unit inversion of $f(t)$ in $\mathbb{Z}[[t_1, \dots, t_k]]$, factorization via the binomial CDF polynomial at $(t_1 \cdots t_k)/f(t)$, identification with `TauCeti.regularizedIncompleteBeta` on $[0, 1]$, total configuration generating series $f(t)^n$, Hadamard coefficient-wise quotient series, and an explicit witness showing non-equality of the Hadamard quotient with the formal incomplete beta series.
  - **Section 3.4 (Testing)**: brute-force finite configuration enumerations cross-checked against the PMF, Fisher exact PMF, and closed-form CDF formulas, alongside concrete $4 \times 3$ matrix and signature instantiations.
  - **Section 5 (Related work — Fisher's exact test)**: `2 × 2` contingency table construction and exact agreement of configuration counts, PMF, and upper-tail CDF with Fisher's exact test when $k = 2$.
  - **Appendix A (Formal Concept Analysis)**: formal context induced by a binary matrix, equivalence between maximal all-ones biclusters and formal concepts `(S, F)`, Galois connection and closure invariance of displaying samples and incidence, and order isomorphism of the concept lattice with its reduced irreducible context.
- **Unformalized software and empirical sections**:
  - Sections 3.1–3.3 describe an external PyPI Python package (`coincidencetest`), command-line interface, and browser GUI, and Section 6 presents figures of empirical TCGA-LUAD gene expression and breast tumor mass cytometry datasets; these software engineering and empirical data artifacts lie outside the scope of the Lean 4 formalization.

## Module Map

| Module | Source Section(s) | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2109_13876/Configurations.lean`](Papers/arxiv_2109_13876/Configurations.lean) | Sections 2.1–2.2 | `restrictCols`, `colSums`, `displayingSamples`, `signatureSamples`, `incidenceStat`, `Signature`, `featureMonomial`, `sampleMonomial`, `rowSubsetsEquivMatrix`, `colSubsetsEquivMatrix`, `fixedColSumsConfigs`, `card_fixedColSumsConfigs` |
| [`Papers/arxiv_2109_13876/IntersectionCounting.lean`](Papers/arxiv_2109_13876/IntersectionCounting.lean) | Section 2.3 (Thm. 1–2, Cor. 3) | `intChoose`, `featurePoly`, `emptyInterCount`, `emptyInterCount_eq_card_configs`, `emptyInterCount_eq_sum_nat`, `bivariateGenPoly`, `card_configsWithIncidence_formula_nat`, `nullConfigPMF`, `incidencePMF`, `incidencePMF_formula` |
| [`Papers/arxiv_2109_13876/ClosedFormCdf.lean`](Papers/arxiv_2109_13876/ClosedFormCdf.lean) | Section 2.3 (Lem. 4–5, Thm. 6) | `lemma_choose_mul_choose_eq`, `lemma_alternating_sum_choose`, `maxComplementFreq`, `cdfNumerator`, `cdfDenominator`, `theorem_cdf_count_formula`, `theorem_cdf_formula`, `theorem_cdf_rat_eq` |
| [`Papers/arxiv_2109_13876/GeneratingFunctions.lean`](Papers/arxiv_2109_13876/GeneratingFunctions.lean) | Section 2.4 | `cumConfigCount`, `cumGenSeries`, `isUnit_featurePoly`, `ratioSeries`, `binomCdfPoly`, `cumGenSeries_eq_featurePoly_pow_mul_binomCdfPoly`, `binomCdfPoly_eval_eq_regularizedIncompleteBeta`, `cdfHadamardRatioSeries`, `cdfHadamardRatioSeries_ne_binomCdfSeries` |
| [`Papers/arxiv_2109_13876/FisherAndFCA.lean`](Papers/arxiv_2109_13876/FisherAndFCA.lean) | Sections 3.4, 5, App. A, Formalization notes | `ContingencyTableTwoByTwo`, `fisherExactPMF`, `incidencePMF_twoFeatures_eq_fisher`, `matrixRel`, `IsMaximalBicluster`, `isMaximalBicluster_iff_concept`, `signatureConcept`, `incidence_intentClosure_eq`, `erratum_theorem1_counterexample`, `erratum_theorem6_counterexample` |
