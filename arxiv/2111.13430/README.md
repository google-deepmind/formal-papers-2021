# A Discrete-Time Epidemic SISI Model (`arXiv:2111.13430v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time SISI epidemic dynamical system studied by S. K.
Shoyimardonov (`arXiv:2111.13430v1`).

## Formalization Notes

All notes below refer to the compiled source `SISI-UzMJ.tex` of
`arXiv:2111.13430v1` (S. K. Shoyimardonov, *"A discrete-time epidemic SISI model"*, *Uzbek
Mathematical Journal*, 2021, Vol. 65, Issue 2, pp. 153–162).

### 1. Proposition 2.1 and Eq. (2.2) (`SISI-UzMJ.tex`, lines 186–200)

- **Source statement**: For non-negative parameters $b, \alpha, \beta_1, \beta_2, k_1, k_2$, the
  simplex invariance $V(S^3) \subseteq S^3$ holds if and only if the nine inequalities `(2.2)` hold;
  moreover, under `(2.2)` the operator $V$ is a quadratic stochastic operator (QSO).
- **Note**: For non-negative parameters, conditions `(2.2)` are necessary and sufficient for
  the unique symmetric homogeneous quadratic representation $V(\lambda)_k = \sum_{i,j} P_{ij,k}
  \lambda_i \lambda_j$ on $S^3$ to have entrywise non-negative coefficients $P_{ij,k} \ge 0$ (that
  is, for $V$ to be a QSO on $S^3$), and therefore `(2.2)` is sufficient for $V(S^3) \subseteq S^3$.
  However, $V(S^3) \subseteq S^3$ only requires copositivity of the four quadratic coordinate forms
  on the probability simplex, which is strictly weaker than $P_{ij,k} \ge 0$. For example, at the
  strictly positive parameter tuple
  $$(b, \alpha, \beta_1, \beta_2, k_1, k_2) = \left(\frac{1}{5}, \frac{1}{10}, \frac{3}{2}, \frac{1}{10}, \frac{1}{2}, 1\right),$$
  every state $(x, u, y, v) \in S^3$ satisfies $\frac{1}{2} u + v \le 1 - x$ and hence
  $$x^{(1)} \ge x + \frac{1}{5}(1 - x) - \frac{3}{2} x(1 - x) = \frac{3}{2}\left(x - \frac{7}{30}\right)^2 + \frac{71}{600} > 0,$$
  with $u^{(1)}, y^{(1)}, v^{(1)} \ge 0$ and $x^{(1)} + u^{(1)} + y^{(1)} + v^{(1)} = 1$, so
  $V(S^3) \subseteq S^3$, whereas $|b - \beta_1 k_2| = \frac{13}{10} > 1$ violates `(2.2)` (reflecting
  $P_{03,0} = -\frac{3}{20} < 0$).
- **Lean formalization (`Papers/arxiv_2111_13430/Model.lean`)**:
  - Repaired characterization and sufficiency: `Papers.arxiv_2111_13430.isQuadraticStochasticOnSimplex_sisiMap_iff`,
    `Papers.arxiv_2111_13430.mapsTo_sisiMap_simplex_of_isSisiQSOCond`, `Papers.arxiv_2111_13430.iterate_sisiMap_mem_simplex`.
  - Counterexample to the forward simplex-invariance implication:
    `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`.

### 2. Theorem 2.4(iii), Proposition 2.3, and Eq. (2.3) (`SISI-UzMJ.tex`, lines 231–285)

- **Source statement**: Theorem 2.4(iii) (line 262) states that if $\beta_1 k_1 < b + \alpha$ (under
  standing QSO parameter conditions `(2.2)` with positive parameters), then the endemic equation
  `(2.3)` has no positive solution $A > 0$. Correspondingly, the last row of
  Proposition 2.3 (line 253) writes $\mathrm{Fix}(V) = \{\lambda_1, \lambda_{17}\}$ whenever
  $\alpha b \beta_1 \beta_2 k_1 > 0$.
- **Note**: In the proof of Theorem 2.4(iii) (lines 280–281), rearranging $f(\bar{x}) <
  g(\bar{x})$ at the equal-slope point $\beta_2 \bar{x} = -b + \sqrt{\frac{\alpha b \beta_2 k_2}{b + \alpha}}$
  yields the exact threshold
  $$k_2 > K_{\mathrm{crit}} := \frac{b(b + \alpha)}{\alpha \beta_2}\left(1 + \sqrt{\frac{\beta_2}{\beta_1}\left(1 - \frac{\beta_1 k_1}{b + \alpha}\right)}\right)^2,$$
  rather than $\frac{b(b + \alpha)}{\alpha \beta_2}\left(\frac{\beta_2}{\beta_1}\left(1 - \frac{\beta_1 k_1}{b + \alpha}\right) + \frac{1}{b}\right)^2$
  (where $1$ inside the square was written as $1/b$). Because $b \in (0, 1)$ can be small, $K_{\mathrm{crit}}$
  can lie strictly inside the admissible QSO region `(2.2)` (the discrete-time counterpart of the
  subcritical endemic steady states / backward bifurcation of the continuous-time SISI model). In
  particular, at the strictly positive interior QSO parameters
  $$(b, \alpha, \beta_1, \beta_2, k_1, k_2) = \left(\frac{1}{10}, \frac{1}{2}, \frac{1}{2}, 1, \frac{1}{5}, \frac{7}{10}\right),$$
  all nine inequalities of `(2.2)` hold strictly and $\beta_1 k_1 = \frac{1}{10} < \frac{3}{5} = b + \alpha$,
  yet equation `(2.3)` admits two distinct positive rational solutions $A_1 = \frac{1}{15}$ and
  $A_2 = \frac{1}{4}$, producing three distinct fixed points $\{\lambda_1, \lambda_{17}(1/15),
  \lambda_{17}(1/4)\}$ in $S^3$; conversely, when $k_2 < K_{\mathrm{crit}}$ (for instance $k_2 = 0$),
  `(2.3)` has zero positive roots and $\mathrm{Fix}(V) \cap S^3 = \{\lambda_1\}$.
- **Lean formalization (`Papers/arxiv_2111_13430/FixedPoints.lean`)**:
  - Unchanged parts of Theorem 2.4: `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_eq` (part (i)) and
    `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_gt` (part (ii)).
  - Sharp subcritical threshold and repaired equivalence: `Papers.arxiv_2111_13430.sisiCritK2`,
    `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2`,
    `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_of_k2_eq_zero`, together with the general $b > 0$
    fixed-point formula `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_pos` and unique-root two-point
    specialization `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_mul_pos`.
  - Subcritical QSO counterexample: `Papers.arxiv_2111_13430.counterexample_thm24_subcritical`.

### 3. Theorem 2.7 (`SISI-UzMJ.tex`, lines 408–466)

- **Source statement**: Theorem 2.7 (lines 408–412) states that if $k_2 = 0$, then for every initial
  point $\lambda^0 = (x^0, u^0, y^0, v^0) \in S^3$ outside $\mathrm{Fix}(V)$, one has
  $\lim_{n \to \infty} V^{(n)}(\lambda^0) = \lambda_1 = (1, 0, 0, 0)$ whenever $u^0 = 0$ or
  $\beta_1 k_1 \le b + \alpha$.
- **Note**: The proof of Theorem 2.7 explicitly uses $b > 0$ both in step 1 (line 427,
  summing $\sum_{k=0}^\infty (1 - b)^k = 1/b$) and in step 2 (line 463, *"from positiveness of $b$
  and from $\bar{u} = 0$ we get $\bar{z} = 0$"*), whereas $b > 0$ is omitted from the theorem
  statement. When $b = 0$ and $k_2 = 0$ — for example $(b, \alpha, \beta_1, \beta_2, k_1, k_2) =
  (0, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}, 0)$, which satisfies all conditions `(2.2)`
  and $\beta_1 k_1 = \frac{1}{4} \le \frac{1}{2} = b + \alpha$ — the initial state $\lambda^0 =
  (\frac{1}{2}, \frac{1}{2}, 0, 0) \in S^3$ is not a fixed point ($V(\lambda^0) = (\frac{3}{8},
  \frac{3}{8}, \frac{1}{4}, 0) \ne \lambda^0$), yet $x^{(n+1)} = x^{(n)} - \frac{1}{4} u^{(n)}
  x^{(n)} \le x^{(n)} \le \frac{1}{2}$ for all $n$, so $V^{(n)}(\lambda^0)$ does not converge to
  $\lambda_1 = (1, 0, 0, 0)$. (Note also a minor typographical slip at the end of the proof on line
  465 writing $\lim_{n \to \infty} x^{(n)} = 0$ in place of $\lim_{n \to \infty} x^{(n)} = 1$.)
- **Lean formalization (`Papers/arxiv_2111_13430/Trajectories.lean`)**:
  - Repaired global convergence theorem under $0 < b$:
    `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`.
  - Non-fixed simplex counterexample at $b = 0$: `Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero`.

## Source & Attribution

- **Title**: *A discrete-time epidemic SISI model*
- **Author**: S. K. Shoyimardonov (V. I. Romanovskiy Institute of Mathematics, Tashkent, Uzbekistan)
- **Copyright**: Copyright © 2021 S. K. Shoyimardonov (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2111.13430 (formalized version: `arXiv:2111.13430v1`,
  2021-11-26); published in *Uzbek Mathematical Journal*, 2021, Vol. 65, Issue 2, pp. 153–162,
  DOI: https://doi.org/10.29229/uzmj.2021-2-14
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2111_13430.lean` and
  `Papers/arxiv_2111_13430/*.lean`) together with `README.md` are an AI-generated
  formalization adapted from the source preprint `arXiv:2111.13430v1`, translating its mathematical
  definitions, propositions, lemmas, and theorems into formally verified Lean 4 code. No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundational Assumptions

All definitions, propositions, lemmas, remarks, and theorems of `arXiv:2111.13430v1` are proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; no external
`megatheorem` axioms are used.

- The two global convergence conjectures recalled from Shoyimardonov (`arXiv:2008.12677v1`) are
  recorded as standalone `Prop` definitions (`Papers.arxiv_2111_13430.SisiBoundaryConjecture` and
  `Papers.arxiv_2111_13430.SisiInteriorConjecture`) and are not assumed as hypotheses of any theorem.
- Three statement discrepancies in `arXiv:2111.13430v1` (the forward direction of Proposition 2.1,
  subcritical backward-bifurcation roots in Theorem 2.4(iii) and Proposition 2.3, and the omitted
  positivity hypothesis $b > 0$ in the statement of Theorem 2.7) are documented in `## Formalization Notes`
  alongside compiling counterexamples and sharp amended theorems.

## Mathematical & Module Structure

General infrastructure for standard probability simplices `Dynamics.simplex`, quadratic stochastic
operators `Dynamics.QuadraticStochasticOperator`, symmetric homogeneous quadratic tensor uniqueness
on the simplex, coordinate Jacobian matrices `Dynamics.fderivMatrix`, and Devaney's spectral
classification and local attraction theorem for attracting fixed points is developed in
`PaperLib.Dynamics.QuadraticStochastic.CoordinateSimplex` and
`PaperLib.Dynamics.QuadraticStochastic.Hyperbolic`.

| Paper Section / Item (`SISI-UzMJ.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Continuous-time SISI systems `(1.1)`–`(1.2)` and QSO preliminaries `(1.3)`–`(1.5)` | `Papers.arxiv_2111_13430.Model`, `PaperLib.Dynamics.QuadraticStochastic.CoordinateSimplex` | `Papers.arxiv_2111_13430.sisiContField`, `Papers.arxiv_2111_13430.sisiNormField`, `Papers.arxiv_2111_13430.sum_sisiContField_of_eq`, `Papers.arxiv_2111_13430.sisiContField_div_population`, `Dynamics.simplex`, `Dynamics.QuadraticStochasticOperator` |
| §2 Discrete SISI operator `(2.1)`, Proposition 2.1 `(2.2)`, Remark 2.2, vertices $\lambda_1$–$\lambda_4$, faces $\Lambda_5$–$\Lambda_{14}$, equilibria $\lambda_{15}$–$\lambda_{17}$ | `Papers.arxiv_2111_13430.Model` | `Papers.arxiv_2111_13430.sisiMap`, `Papers.arxiv_2111_13430.IsSisiQSOCond`, `Papers.arxiv_2111_13430.sisiQSO`, `Papers.arxiv_2111_13430.isQuadraticStochasticOnSimplex_sisiMap_iff`, `Papers.arxiv_2111_13430.mapsTo_sisiMap_simplex_of_isSisiQSOCond`, `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`, `Papers.arxiv_2111_13430.sisiMap_eq_id_of_k_eq_zero`, `Papers.arxiv_2111_13430.sisiMap_eq_id_of_beta_eq_zero`, `Papers.arxiv_2111_13430.sisiLambda1`–`Papers.arxiv_2111_13430.sisiLambda17`, `Papers.arxiv_2111_13430.IsSisiEndemicRoot` |
| §2 Proposition 2.3 — fixed-point classification on $S^3$ | `Papers.arxiv_2111_13430.FixedPoints` | `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_pos`, `Papers.arxiv_2111_13430.mem_sisiSimplexFixedPts_of_b_eq_zero`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_eq_zero_pos`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_alpha_eq_zero_lt`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_beta2_eq_zero_lt`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_mul_pos` |
| §2 Theorem 2.4 and Eqs. (2.3)–(2.4) — positive endemic roots | `Papers.arxiv_2111_13430.FixedPoints` | `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_eq`, `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_gt`, `Papers.arxiv_2111_13430.sisiCritK2`, `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2`, `Papers.arxiv_2111_13430.counterexample_thm24_subcritical` |
| §2 Definition 2.5, Conjecture 1, Theorem 2.6, and Eq. (2.5) — local attraction of $\lambda_{16}$ at $\beta_2 = 0$ | `PaperLib.Dynamics.QuadraticStochastic.Hyperbolic`, `Papers.arxiv_2111_13430.Trajectories` | `Dynamics.IsHyperbolicFixedPt`, `Dynamics.IsSpectralAttractingFixedPt`, `Dynamics.IsSpectralRepellingFixedPt`, `Dynamics.IsSaddleFixedPt`, `Papers.arxiv_2111_13430.SisiBoundaryConjecture`, `Papers.arxiv_2111_13430.sisiJacobian`, `Papers.arxiv_2111_13430.det_sisiJacobian_sisiLambda16_sub_smul`, `Papers.arxiv_2111_13430.isSpectralAttractingFixedPt_sisiLambda16`, `Papers.arxiv_2111_13430.exists_open_nhds_tendsto_sisiLambda16` |
| §2 Conjecture 2, Lemma 2.8, Theorem 2.7, and Eqs. (2.6)–(2.7) — global convergence at $k_2 = 0$ | `Papers.arxiv_2111_13430.Trajectories` | `Papers.arxiv_2111_13430.SisiInteriorConjecture`, `Papers.arxiv_2111_13430.sisiReducedStep`, `Papers.arxiv_2111_13430.sisiInvariantCone`, `Papers.arxiv_2111_13430.sisiReducedStep_mem_sisiInvariantCone`, `Papers.arxiv_2111_13430.tendsto_iterate_sisiMap_sisiLambda1_of_k2_eq_zero`, `Papers.arxiv_2111_13430.counterexample_thm27_b_eq_zero`, `Papers.arxiv_2111_13430.exists_sisi_intended_domain_witnesses` |
