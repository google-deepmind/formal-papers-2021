# C-MinHash: Practically Reducing Two Permutations to Just One (`arXiv:2109.04595`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems of Xiaoyun Li and
Ping Li, *C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`),
covering classical MinHash (Algorithm 1), two-permutation C-MinHash-$(\sigma,\pi)$ (Algorithm 2,
Theorem 2.1), and single-permutation C-MinHash-$(\pi,\pi)$ (Algorithm 3, Definition 3.1,
Theorem 3.1, Appendix A, and asymptotic unbiasedness as $D \to \infty$). Section 4 of the paper
contains empirical experiments only (tables and plots, no theoretical claims).

## Source & Attribution

- **Title**: *C-MinHash: Practically Reducing Two Permutations to Just One*
- **Author(s)**: Xiaoyun Li, Ping Li
- **Copyright**: Copyright © 2021 Xiaoyun Li, Ping Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04595 (`arXiv:2109.04595v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2109_04595.lean`: Public umbrella entrypoint re-exporting all submodules.
- `Papers/arxiv_2109_04595/Defs.lean`: Binary-vector supports, common/union cardinalities $(a, f)$,
  Jaccard similarity bridged to `Cslib.Probability.jaccard`, discrete uniform probability measures
  built on `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.Probability.PMF.iid`, circulant
  shifts $\pi_{\rightarrow k}$, Algorithms 1–3, and Definition 3.1 (`LocType`, `locVec`, `locSet`).
- `Papers/arxiv_2109_04595/MinHash.lean`: Classical MinHash single-hash collision probability (via
  `Cslib.Probability.collisionProb_minHash`), unbiasedness, and variance $J(1 - J)/K$.
- `Papers/arxiv_2109_04595/TwoPerm.lean`: Unbiasedness of C-MinHash-$(\sigma,\pi)$, exact strict
  negative pairwise covariance for distinct shifts $1 \le k_1 \ne k_2 \le D$, sharp repaired
  Theorem 2.1 ($2 \le K \le D$, $J \in (0, 1)$), non-strict bound ($1 \le K \le D$), and the
  $K = 1$ boundary counterexample.
- `Papers/arxiv_2109_04595/OnePermFormula.lean`: Exact quantities of Theorem 3.1, with the 6-class
  multivariate hypergeometric mass $P_j(Z)$ defined via
  `TauCeti.Probability.multivariateHypergeometricMeasure`, together with the repaired RHS, literal
  printed variants (`main.tex:284, 290`), and finite bijection/powerset counting lemmas.
- `Papers/arxiv_2109_04595/OnePermCount.lean`: Appendix A collision decomposition
  (`collEvent`, Eq. `\ref{thm4-eqn2}`) and fixed-complement conditional permutation counts for all
  nine cases (Cases 1a–3c, `main.tex:865-967`).
- `Papers/arxiv_2109_04595/OnePerm.lean`: Powerset averaging over 6-cell fibers, Theorem 3.1
  (`cMinHashOnePerm_collisionProb_eq`), and estimator expectation (`cMinHashOnePermEstimator_expect_eq`).
- `Papers/arxiv_2109_04595/OnePermBias.lean`: Quantitative finite-sample bias bound
  $|\mathbb{E}[\hat J_{\pi,\pi}] - J| \le f^2 / D$, asymptotic unbiasedness as $D \to \infty$,
  concrete finite-$D$ bias witness ($D = 3, K = 1$), counterexamples to the literal `main.tex:284`
  and `main.tex:290` formulas, and intended-domain joint non-vacuity witnesses.

### Upstream Reuse

- `Cslib.Probability.jaccard`, `Cslib.Probability.minHash`,
  `Cslib.Probability.collisionProb_minHash` (`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`)
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.iid`,
  `Cslib.Probability.PMF.iid_uniformOfFintype` (`Cslib.Probability.PMF`,
  `CslibFrontier.Probability.IID`)
- `TauCeti.Probability.multivariateHypergeometricMeasure`,
  `TauCeti.Probability.multivariateHypergeometricMeasure_real_singleton`
  (`TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic`)
- `ProbabilityTheory.variance`, `ProbabilityTheory.covariance` (`Mathlib.Probability.Moments.Variance`)

## Statement Correspondence

| Paper Item | Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_04595.*`) | Notes |
| --- | --- | --- | --- |
| Jaccard $J = a / f$ | §1, Eq. (`\ref{def:a,f}`), L72–82 | `jaccardVec`, `jaccardVec_eq_div`, `jaccardVec_eq_ratCast` | Bridged to `Cslib.Probability.jaccard` |
| Algorithm 1 (MinHash) & Eq. (`\ref{MH-estimator}`) | §2, L115–145 | `minHashVal`, `minHashEstimator`, `minHashMeasure` | Reuses `Cslib.Probability.minHash` & `iid` |
| Eq. (`\ref{MH-var}`) (MinHash mean & variance) | §2, L146–151 | `minHash_collisionProb`, `minHashEstimator_expect`, `minHashEstimator_variance` | Reuses `collisionProb_minHash` |
| Algorithm 2 (C-MinHash-$(\sigma,\pi)$) & Eq. (`\ref{est:2-perm}`) | §2, L161–213 | `circShift`, `shiftPerm`, `cMinHashTwoPermVal`, `cMinHashTwoPermEstimator`, `twoPermMeasure` | Exact 0-based `Fin D` model |
| Unbiasedness of $\hat J_{\sigma,\pi}$ | §2, L215–217 | `cMinHashTwoPerm_collisionProb`, `cMinHashTwoPermEstimator_expect` | Holds for all $K > 0$ |
| Theorem 2.1 (``) | §2, L215–217 | `cMinHashTwoPerm_variance_lt_minHash`, `cMinHashTwoPerm_variance_le_minHash`, `cMinHashTwoPerm_cov_lt_zero` | Sharp repair adding $K \ge 2$; see notes |
| Algorithm 3 (C-MinHash-$(\pi,\pi)$) & Eq. (`\ref{est:1-perm}`) | §3, L223–269 | `cMinHashOnePermVal`, `cMinHashOnePermEstimator`, `onePermMeasure` | Single permutation $\pi$ |
| Definition 3.1 (``, location vector) | §3, L273–276 | `LocType`, `locVec`, `locSet` | Partition $\mathcal B_1, \mathcal B_2, \mathcal B_3$ |
| Theorem 3.1 (``) | §3, L277–299 & App. A, L838–969 | `cMinHashOnePerm_collisionProb_eq`, `cMinHashOnePermEstimator_expect_eq` | Repaired to match Appendix A; see notes |
| Finite-$D$ bias remark | §3, L272–274 | `cMinHashOnePermEstimator_biased_example` | Exact $5/6 \ne 1/2$ at $D = 3, K = 1$ |
| Vanishing bias as $D \to \infty$ | §3, L303 | `cMinHashOnePerm_collisionProb_bias_le`, `cMinHashOnePermEstimator_bias_le`, `cMinHashOnePermEstimator_bias_tendsto_zero` | Explicit bound $f^2 / D \to 0$ |
| Non-vacuity witnesses | — | `nonvacuity_two_perm_theorem`, `nonvacuity_mean_M2_theorem` | Concrete $D = 4, K = 2, a = 2, f = 3$ |

## Formalization Notes

Three compiled-source discrepancies were identified in `main.tex`
(`arXiv:2109.04595`). In each case, a public counterexample theorem is proved unconditionally
under standard Lean axioms alongside the repaired statement:

1. **Theorem 2.1 (``, `main.tex:215-217`) — missing $K \ge 2$ hypothesis**:
   The statement asserts strict variance reduction $\mathrm{Var}[\hat J_{\sigma,\pi}] <
   \mathrm{Var}[\hat J_{MH}]$ for $K \le D$ and $J \in (0, 1)$, omitting the requirement $K \ge 2$.
   When $K = 1$, there are no off-diagonal shift pairs, so $\mathrm{Var}[\hat J_{\sigma,\pi}] =
   \mathrm{Var}[\hat J_{MH}]$ identically (`cMinHashTwoPerm_variance_eq_minHash_of_K_eq_one`),
   witnessed explicitly at $D = 2, K = 1, J = 1/2$ with both variances equal to $1/4$ in
   `Papers.arxiv_2109_04595.theorem_two_perm_strict_fails_at_K_one`. The repaired strict
   inequality holds for all $2 \le K \le D$ and $J \in (0, 1)$
   (`Papers.arxiv_2109_04595.cMinHashTwoPerm_variance_lt_minHash`), and the non-strict
   inequality holds for all $1 \le K \le D$
   (`Papers.arxiv_2109_04595.cMinHashTwoPerm_variance_le_minHash`).

2. **Theorem 3.1 (``, `main.tex:278, 284`) — range of $j$ and missing $j = i^*$
   guard in Case 1b**:
   Line 278 writes "$a \le j \le D$" for the range of the minimum hash value $j$, whereas in
   Appendix A (and whenever $a > 1$) the minimum value $j$ can take any value $1 \le j \le D$
   (encoded as `j : Fin D`, with $f > 0$ implicit from $J = a/f$ in Eq. `\ref{def:a,f}`).
   Moreover, the final sum in `main.tex:284` reads
   $\sum_{i \in \mathcal{B}_1} (1 - z_{-,1} / n_{-,1}(i^*)) \tilde P_1$, omitting the indicator
   condition $j = i^*$ derived in Appendix A Case 1b (Eq. `\ref{thm4-1=}`, `main.tex:895-899`).
   On $D = 3$, $\bm v = (1, 1, 0)$, $\bm w = (1, 0, 0)$ ($\bm x = (O, \times, -)$, $a = 1$,
   $f = 2$), $k = 1$, the literal formula evaluates to $4/3 > 1$ while the true collision
   probability is $5/6$, as proved in
   `Papers.arxiv_2109_04595.theorem_mean_M2_literal_false`.

3. **Theorem 3.1 (``, `main.tex:290`) — $q = 3, j > i^*$ branch in
   $\Psi_q(j)$**:
   Line 290 writes a single expression for the $j > i^*$ sum inside $\Psi_q(j)$ using the
   complement factors $(1 - z_{-,q}/n_{-,q}(j))(1 - z_{-,p}/n_{-,p}(j))$ for all $q \in \{1, 2, 3\}$.
   For $q = 3$ ($i \in \mathcal{B}_3$), the event requires $i \notin \mathcal{M}_{\leftarrow k}^c$
   together with $j^\# \in \mathcal{M}_{\leftarrow k}^c$ (not $j^\# \notin
   \mathcal{M}_{\leftarrow k}^c$), matching Appendix A Case 3c (Eq. `\ref{thm4-3>}`,
   `main.tex:964`):
   $\mathbbm{1}_3^\# \frac{z_{-,3}}{n_{-,3}(j)}\frac{n_{-,3}(j) - z_{-,3}}{n_{-,3}(j) - 1} +
   \left(1 - \frac{z_{-,3}}{n_{-,3}(j)}\right) \sum_{p \in \{1, 2\}} \mathbbm{1}_p^\#
   \frac{z_{-,p}}{n_{-,p}(j)}$ (note also that Appendix A lines 912, 936, and 964 omit the factor
   $\tilde P_q$, and line 965 contains an algebraic typo). Even after restoring $j = i^*$ in
   Case 1b, the literal `main.tex:290` expression for $q = 3$ evaluates to $2/3 \ne 5/6$ on the
   same $D = 3$ instance, as proved in
   `Papers.arxiv_2109_04595.theorem_mean_M2_case3c_literal_false`. With both repairs applied,
   `Papers.arxiv_2109_04595.cMinHashOnePerm_collisionProb_eq` holds identically for every
   dimension $D$, binary vector pair $(\bm v, \bm w)$ with $f > 0$, and shift $k \in \mathbb{N}$.
