# Local and Global Comparison of Nonsymmetric Generalized Bajraktarević Means

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `main.tex` (`arXiv:2112.11871v2`, submitted 2021-12-22; Richárd Grünwald and Zsolt Páles, *"Local and global comparison of nonsymmetric generalized Bajraktarević means"*).

### 1. Typographical Misprint in Section 2, Corollary 3 (`main.tex:359–360`)

- **Compiled source statement**: In the necessity sentence of Corollary 3 (`main.tex:359–360`), the comparison reads:
  > *"If $A_{f,p}$ is locally smaller than $A_{f,p}$, then there exist $\gamma > 0$ and $\delta \in \mathbb{R}$ such that (10) holds and $a \le b + 2\delta$."*
- **Note**: Because $A_{f,p}$ is always locally smaller than itself by reflexivity, the literal assumption $A_{f,p} \le_{\mathrm{loc}} A_{f,p}$ places no constraint linking $(a, p)$ to $(b, q)$. In the proof immediately following (`main.tex:362–368`), the authors apply Corollary 2 to $A_{f,p}$ and $A_{g,q}$, confirming that the intended hypothesis is $A_{f,p} \le_{\mathrm{loc}} A_{g,q}$.
- **Counterexamples**:
  - `Papers.arxiv_2112_11871.corLCpp_literal_counterexample` (`Papers/arxiv_2112_11871/LocalComparison.lean`) provides a counterexample to the literal statement on $I = (1, 2) \subseteq (0, \infty)$ with $n = 2$, $a = 2$, $b = 0$, $\lambda_i = \mu_i = 1$, and $\alpha_i = \beta_i = 0$, where $A_{f,p} \le_{\mathrm{loc}} A_{f,p}$ holds identically while $\beta_i = \alpha_i + \delta$ forces $\delta = 0$ and hence $2 \le 0$.
  - `Papers.arxiv_2112_11871.corLCpp_literal_counterexample_identical` refutes even the specialized case $(\mu, \beta) = (\lambda, \alpha)$ with $b < a$.
- **Amended formalization**: `Papers.arxiv_2112_11871.corLCpp_necessary` and `Papers.arxiv_2112_11871.corLCpp` state the intended necessity hypothesis `IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha) (powerLogGen b) (powerWeight mu beta)`.

### 2. Omitted `n ≥ 2` Arity Hypothesis in Section 3, Theorem 7 and Theorem 8 (`main.tex:480–532`)

- **Compiled source statements**: Section 1 introduces $n$-variable means without globally restricting to $n \ge 2$, and while Section 2 explicitly states $n \ge 2$ in Theorem A, Theorem 1, Corollary 2, and Corollary 3, and Section 3 states $n \ge 2$ in Corollary 9 and Corollary 10, the hypotheses of Theorem 7 (`main.tex:480–490`) and Theorem 8 (`main.tex:518–523`) omit the arity assumption $n \ge 2$. Both proofs (`main.tex:493, 528`) invoke Theorem 1, which requires $n \ge 2$.
- **Note**: When $n = 1$, any generalized Bajraktarević mean reduces to the coordinate projection $A_{f,p}(x_1) = x_1$ (`Real.bajraktarevicMean_finOne`), so $A_{f,p}$ and $A_{g,q}$ are identical (hence both globally and locally comparable) for every choice of strictly monotone generators and positive weights, regardless of monotonicity of $|g'/f'|$ or $q_0 / p_0$.
- **Counterexamples**:
  - `Papers.arxiv_2112_11871.thm3_n_eq_one_counterexample` (`Papers/arxiv_2112_11871/SameWeight.lean`) refutes Theorem 7 for $n = 1$ on $I = (0, 1)$ with $f(x) = x^2$, $g(x) = x$, and $p_1(x) = 1$, where global comparison holds trivially while $|g'(x)/f'(x)| = 1/(2x)$ is strictly decreasing.
  - `Papers.arxiv_2112_11871.thm4_n_eq_one_counterexample` (`Papers/arxiv_2112_11871/SameGenerator.lean`) refutes Theorem 8 for $n = 1$ on $I = (0, 1)$ with $f(x) = x$, $p_1(x) = x$, and $q_1(x) = 1$, where global comparison holds trivially while $q_0(x)/p_0(x) = 1/x$ is strictly decreasing.
- **Amended formalization**: `Papers.arxiv_2112_11871.thm3_tfae` (`SameWeight.lean`) and `Papers.arxiv_2112_11871.thm4_tfae` (`SameGenerator.lean`) incorporate the explicit hypothesis `2 ≤ n` (and their pairwise corollaries inherit it).

## Source & Attribution

- **Title**: *Local and global comparison of nonsymmetric generalized Bajraktarević means*
- **Author(s)**: Richárd Grünwald, Zsolt Páles
- **Copyright**: Copyright © 2021 Richárd Grünwald, Zsolt Páles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11871 (`arXiv:2112.11871v2`, submitted 2021-12-22); J. Math. Anal. Appl. 512 (2022) Paper No. 126172
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary theorems, main theorems, remarks, and corollaries in Sections 1–3 of `main.tex` (`arXiv:2112.11871v2`) completely and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or `sorry`s.

- **Section 1 & Preliminaries** (`Defs.lean`): generalized Bajraktarević means $A_{f,p}$ (`genBajraktarevicMean`), weight sums $p_0$ (`weightSum`), local and global comparison (`IsLocallySmaller`, `IsGloballySmaller`), power weights (`powerWeight`), power-logarithmic generators (`powerLogGen`), Stolarsky difference quotients (`stolarskyDiffQuot`), the strict mean property (`genBajraktarevicMean_strictMean`), global-to-local implication (`isLocallySmaller_of_isGloballySmaller`), the Páles–Zakaria local comparison theorem (`thmPZ17` and components), and the Grünwald–Páles diagonal derivative formulas and $C^\ell$ regularity (`lemDB_part1`, `lemDB_part2a`, `lemDB_part2b`, `lemDB_contDiffOn`).
- **Section 2 — Local Comparison** (`LocalComparison.lean`): first- and second-order necessary and sufficient conditions for local comparison (`thm1NC_necessary_weights`, `thm1NC_necessary_monotone`, `thm1NC_sufficient`, `thm1NC`), specializations to power-weight families (`corLCp_*`, `corLCp`) and generalized power means (`corLCpp_*`, `corLCpp`), counterexamples refuting a typographical misprint in Corollary 3 (`corLCpp_literal_counterexample`, `corLCpp_literal_counterexample_identical`), and a concrete 3-variable separation witness showing local comparability without global comparability (`localComparison_not_globalComparison_witness`).
- **Section 3 — Global Comparison** (`GlobalComparison.lean`, `SameWeight.lean`, `SameGenerator.lean`): the general global comparison theorem (`thm2`), monotonicity consequence (`rem1`), monotonicity-based global criterion (`thm2_plus`), six-way same-weight equivalence (`thm3_tfae`, `thm3_unconditional`, and pairwise equivalences, with the repaired `2 ≤ n` arity bound and `thm3_n_eq_one_counterexample`), three-way same-generator equivalence (`thm4_tfae`, `thm4_unconditional`, and pairwise equivalences, generalizing $C^2$ regularity on $f$ to `DifferentiableOn ℝ f I` with nonvanishing derivative, with the repaired `2 ≤ n` arity bound and `thm4_n_eq_one_counterexample`), power-weight and power-logarithmic global comparison corollaries (`cor2_of_params`, `cor2`, `cor3_of_params`, `cor3`), and a concrete 3-variable global comparison witness (`powerLogGen_globalComparison_witness`).

## Source-to-Module Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1), Eq. (2) | `Papers/arxiv_2112_11871/Defs.lean` | `weightSum`, `genBajraktarevicMean`, `IsLocallySmaller`, `IsGloballySmaller`, `genBajraktarevicMean_strictMean`, `isLocallySmaller_of_isGloballySmaller` |
| Sec. 2, Theorem A, Lemma A | `Papers/arxiv_2112_11871/Defs.lean` | `thmPZ17_firstOrder`, `thmPZ17_secondOrder_necessary`, `thmPZ17_sufficient`, `thmPZ17`, `lemDB_part1`, `lemDB_part2a`, `lemDB_part2b`, `lemDB_contDiffOn` |
| Sec. 2–3, Eq. (9), Eq. (13), $g_{r,s}$ | `Papers/arxiv_2112_11871/Defs.lean` | `powerWeight`, `powerLogGen`, `stolarskyDiffQuot`, `stolarskyDiffQuot_le_of_min_max` |
| Sec. 2, Theorem 1 | `Papers/arxiv_2112_11871/LocalComparison.lean` | `thm1NC_necessary_weights`, `thm1NC_necessary_monotone`, `thm1NC_sufficient`, `thm1NC` |
| Sec. 2, Corollary 2 | `Papers/arxiv_2112_11871/LocalComparison.lean` | `corLCp_necessary_params`, `corLCp_necessary_monotone`, `corLCp_sufficient`, `corLCp` |
| Sec. 2, Corollary 3 | `Papers/arxiv_2112_11871/LocalComparison.lean` | `corLCpp_necessary`, `corLCpp_sufficient`, `corLCpp`, `corLCpp_literal_counterexample`, `corLCpp_literal_counterexample_identical` |
| Sec. 3, Theorem 4, Remark 5, Theorem 6 | `Papers/arxiv_2112_11871/GlobalComparison.lean` | `thm2`, `rem1`, `thm2_plus` |
| Sec. 3, Corollary 9, Corollary 10 | `Papers/arxiv_2112_11871/GlobalComparison.lean` | `cor2_of_params`, `cor2`, `cor3_of_params`, `cor3`, `powerLogGen_globalComparison_witness` |
| Sec. 3, Theorem 7 | `Papers/arxiv_2112_11871/SameWeight.lean` | `thm3_tfae`, `thm3_unconditional`, `thm3_globally_iff_locally`, `thm3_locally_iff_monotone`, `thm3_globally_iff_monotone`, `thm3_monotone_iff_logDeriv_le`, `thm3_logDeriv_le_iff_convex_concave`, `thm3_globally_iff_convex_concave`, `thm3_locally_iff_convex_concave`, `thm3_globally_iff_gsc`, `thm3_locally_iff_gsc`, `thm3_monotone_iff_gsc`, `thm3_n_eq_one_counterexample` |
| Sec. 3, Theorem 8 | `Papers/arxiv_2112_11871/SameGenerator.lean` | `thm4_tfae`, `thm4_unconditional`, `thm4_globally_iff_locally`, `thm4_locally_iff_weights_monotone`, `thm4_globally_iff_weights_monotone`, `thm4_n_eq_one_counterexample` |
