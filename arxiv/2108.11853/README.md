# Lower Bounds for Integration and Recovery in $L_2$ (`arXiv:2108.11853v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lower bounds for integration and recovery in $L_2$* by Aicke Hinrichs,
David Krieg, Erich Novak, and Jan Vybíral, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
`main.tex` (`arXiv:2108.11853v2`, Aicke Hinrichs, David Krieg,
Erich Novak, and Jan Vybíral, *Lower bounds for integration and recovery in $L_2$*, *Journal of
Complexity* 72 (2022), 101662).

### 1. Constant Factor in Lemma 1 (`main.tex` lines 622 and 661)

* **Compiled statement (`main.tex` lines 610–624)**: For a nonnegative sequence
  $\gamma \in \ell_2(\mathbb{Z})$ non-increasing on $\mathbb{N}_0$ with $\gamma_{-k} \ge \gamma_k$
  for $k \in \mathbb{N}$ and
  $$n(r) := \left\lfloor \frac{\left(\sum_{j \ge r} \gamma_j^2\right)^2}{2 \sum_{j \ge r} \gamma_j^4} \right\rfloor,$$
  Lemma 1 states that
  $$e_{n(r)}(H_\gamma, \mathrm{INT})^2 \ge \frac{1}{2(n(r) + 1)} \sum_{j \ge r} \gamma_j^2.$$
* **Note**: In the proof (`main.tex` lines 655–661), the floor definition
  $n(r) = \lfloor \|\tilde\gamma\|_2^2 / (2 \tilde\gamma_0^2) \rfloor$ satisfies
  $n(r) + 1 > \|\tilde\gamma\|_2^2 / (2 \tilde\gamma_0^2)$, which rearranges to
  $\tilde\gamma_0^2 > \|\tilde\gamma\|_2^2 / (2(n(r) + 1))$. Dividing $\tilde\gamma_0^2$ by $2$ in
  line 661 therefore yields
  $$e_{n(r)}(H_\gamma, \mathrm{INT})^2 \ge \frac{\tilde\gamma_0^2}{2} \ge \frac{\|\tilde\gamma\|_2^2}{4(n(r) + 1)} = \frac{1}{4(n(r) + 1)} \sum_{j \ge r} \gamma_j^2,$$
  with denominator $4(n(r) + 1)$ rather than $2(n(r) + 1)$.
* **Counterexample and formalization**:
  - `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two`
    (`Papers/arxiv_2108_11853/FiniteTraceLower.lean`) constructs an explicit strictly positive,
    symmetric, non-increasing sequence $\gamma \in \ell_2(\mathbb{Z})$ on an infinite-dimensional
    space $H_\gamma$ satisfying all standing hypotheses of Lemma 1 for which $n(0) = 2$ and
    $$e_2(H_\gamma, \mathrm{INT})^2 < \frac{1}{2(n(0) + 1)} \sum_{j \ge 0} \gamma_j^2.$$
  - `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge`
    (`Papers/arxiv_2108_11853/FiniteTraceLower.lean`) proves the sharp bound with constant
    $\frac{1}{4(n(r) + 1)}$. Using the unrounded intermediate inequality
    `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail` (`main.tex` lines 650–674),
    Theorem 2 holds with its stated constant $\frac{1}{8n}$
    (`Papers.arxiv_2108_11853.frequently_sq_periodicSamplingNumber_interleaveSeq_ge`).

### 2. Complex Modulus in Lemma 3 (`main.tex` line 870)

* **Compiled statement (`main.tex` lines 865–872 and 919–921)**: For a $1$-periodic function
  $f = \sum_{m \in \mathbb{Z}} \alpha_m e_m$ with $e_m(x) = e^{2\pi i m x}$, Lemma 3 writes
  $$\|f - S_n(f)\|_2^2 = \sum_{|j| > n} \alpha_j^2 + \sum_{|k| \le n} \left| \sum_{\theta \in \mathbb{Z} \setminus \{0\}} \alpha_{k + \theta(2n+1)} \right|^2,$$
  omitting modulus bars on $\alpha_j^2$ in the first sum even though the complex exponential
  Fourier coefficients $\alpha_j \in \mathbb{C}$ need not be real (even for real-valued $f$).
* **Counterexample and formalization**:
  - `Papers.arxiv_2108_11853.exists_counterexample_unmodulused_dirichlet_error`
    (`Papers/arxiv_2108_11853/FiniteTraceUpper.lean`) verifies that for the real-valued
    $1$-periodic trigonometric polynomial
    $f(x) = \sin(6\pi x) = -\frac{i}{2} e_3(x) + \frac{i}{2} e_{-3}(x)$ at $n = 1$,
    $\alpha_3^2 + \alpha_{-3}^2 = -\frac{1}{2} \ne \frac{1}{2} = \|f - S_1(f)\|_2^2$.
  - `Papers.arxiv_2108_11853.norm_sq_sub_dirichletApproxLp` and
    `Papers.arxiv_2108_11853.norm_sq_toLpCLM_sub_dirichletSamplingAlg`
    (`Papers/arxiv_2108_11853/FiniteTraceUpper.lean`) formalize the identity with
    $\sum_{|j| > n} \|\alpha_j\|^2$.

### 3. Additional Notation Notes in Section 1 (`main.tex` lines 202, 206, 249–250)

* **Exponent $2$ and conjugation in the `[HKNV, Proposition 1]` summary (`main.tex` lines 202, 206)**:
  The introductory display at line 202 writes $e_n(H, \mathrm{INT}_h) \ge \|h\|_H^2 - \alpha^{-1}$
  without squaring the left-hand side (and writes $h(x_j) h(x_k)$ rather than
  $h(x_j) \overline{h(x_k)}$ at line 206 for complex-valued spaces). The squared form
  $e_n(H, \mathrm{INT}_h)^2 \ge \|h\|_H^2 - \alpha^{-1}$ is used in the proof of Theorem 1
  (`main.tex` lines 559–565) and formalized in
  `Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef` and
  `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`
  (`Papers/arxiv_2108_11853/RecoverySetup.lean`).
* **Complex modulus in the $H_\gamma$ norm (`main.tex` lines 249–250)**: The norm formula for
  $f = \sum_{j \in \mathbb{Z}} \alpha_j e_j$ is written with $\alpha_j^2 / \gamma_j^2$ rather than
  $|\alpha_j|^2 / \gamma_j^2$; `Papers.arxiv_2108_11853.norm_sq_periodicSobolev`
  (`Papers/arxiv_2108_11853/PeriodicSobolev.lean`) uses $\|\alpha_j\|^2 / \gamma_j^2$.

## Source & Attribution

- **Title**: *Lower bounds for integration and recovery in $L_2$*
- **Author(s)**: Aicke Hinrichs, David Krieg, Erich Novak, Jan Vybíral
- **Copyright**: Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, Jan Vybíral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11853v2 (`arXiv:2108.11853v2`); DOI: https://doi.org/10.1016/j.jco.2022.101662; *Journal of Complexity* 72 (2022), 101662
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, intermediate lemmas, propositions, and
main theorems in `main.tex` (`arXiv:2108.11853v2`), proving every
result under standard Lean axioms:

1. **General RKHS $L_2$-Recovery, Sampling, and Quadrature Setup (`RecoverySetup.lean`)**:
   - Vybíral's Schur-product rank-one lower bound for positive semidefinite matrices
     (`Papers.arxiv_2108_11853.posSemidef_vybiral_hadamard_conj`,
     `Papers.arxiv_2108_11853.posSemidef_hadamard_map_star_sub_vecMulVec_diag`).
   - Reproducing kernel Hilbert spaces embedded in $L_2(D, \mu)$
     (`Papers.arxiv_2108_11853.IsEmbeddedRKHS`, `Papers.arxiv_2108_11853.toLpCLM`), general linear
     algorithms and approximation numbers $a_n(H, L_2)$
     (`Papers.arxiv_2108_11853.approxNumber`,
     `Papers.arxiv_2108_11853.approxNumber_eq_iInf_linearAlg`), sampling algorithms and sampling
     numbers $g_n(H, L_2)$ (`Papers.arxiv_2108_11853.samplingNumber`,
     `Papers.arxiv_2108_11853.approxNumber_le_samplingNumber`), and weighted numerical integration
     $e_n(H, \mathrm{INT}_h)$ with the reduction $e_n(H, \mathrm{INT}_h) \le g_n(H, L_2)$
     (`Papers.arxiv_2108_11853.intQuadError_le_samplingNumber`).
   - Equivalence between squared quadrature error lower bounds and kernel-matrix positive
     semidefiniteness (`Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef`,
     `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`).
   - Eventual asymptotic relations $\preccurlyeq$, $\succcurlyeq$, $\asymp$
     (`Papers.arxiv_2108_11853.asympLe`, `Papers.arxiv_2108_11853.asympGe`,
     `Papers.arxiv_2108_11853.asympEq`).
2. **Univariate Periodic Sobolev Spaces $H_\gamma$ (`PeriodicSobolev.lean`)**:
   - Construction of $H_\gamma$ on $[0, 1]$ for $\gamma \in \ell_2(\mathbb{Z})$, Fourier series
     expansion, reproducing kernel $K(x, y) = \sum_{j \in \mathbb{Z}} \gamma_j^2 e_j(x - y)$,
     compact embedding into $L_2([0, 1]; \mathbb{C})$, uniform integration $\mathrm{INT}$,
     contractive inclusions, and identification of singular values with decreasing rearrangements.
3. **Finite-Trace Lower Bounds (`FiniteTraceLower.lean`, Section 2)**:
   - **Theorem 1**: autocorrelation lower bound
     $e_n(H_\gamma, \mathrm{INT})^2 \ge \gamma_0^2 (1 - n \gamma_0^2 / \|\gamma\|_2^2)$
     (`Papers.arxiv_2108_11853.sq_periodicIntError_autocorrSeq_ge`).
   - **Lemma 1**: monotone tail-weight lower bound with sample budget $n(r)$
     (`Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail`,
     `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge`, and
     the constant-factor counterexample
     `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two`; see
     [Formalization Notes](#formalization-notes)).
   - **Theorem 2**: existence of $\gamma \in \ell_2(\mathbb{Z})$
     with prescribed antitone singular values $a \in \ell_2(\mathbb{N}_0)$ satisfying
     $g_n(H_\gamma, L_2)^2 \ge \frac{1}{8n} \sum_{k \ge n} a_k(H_\gamma, L_2)^2$ for infinitely
     many $n$ (`Papers.arxiv_2108_11853.exists_periodicSobolev_frequently_sq_samplingNumber_ge`).
   - **Lemma 2 and Theorem 3**: eventual lower bounds
     $e_n(H_\gamma, \mathrm{INT})^2 \succcurlyeq \frac{1}{n} \sum_{j \ge n} \gamma_j^2$
     under dyadic regularity $\gamma_{2k} \ge b \gamma_k$
     (`Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_of_doubling`,
     `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_interleaveSeq`).
4. **Finite-Trace Upper Bounds (`FiniteTraceUpper.lean`, Section 3)**:
   - **Lemma 3**: exact Parseval error formula for equidistant Dirichlet-kernel recovery $S_n(f)$
     (`Papers.arxiv_2108_11853.norm_sq_sub_dirichletApproxLp`,
     `Papers.arxiv_2108_11853.norm_sq_toLpCLM_sub_dirichletSamplingAlg`; see
     [Formalization Notes](#formalization-notes)).
   - **Proposition 1**: worst-case error upper bounds for $S_n$ and midpoint quadrature $Q_n$
     (`Papers.arxiv_2108_11853.worstCaseQuadError_midpointQuadRule_le`,
     `Papers.arxiv_2108_11853.worstCaseError_dirichlet_le`,
     `Papers.arxiv_2108_11853.sq_periodicSamplingNumber_le_of_symm_antitone`).
   - Asymptotics for borderline logarithmic Sobolev sequences `Papers.arxiv_2108_11853.logSobolevSeq`.
5. **Tight Borderline Sobolev Asymptotics (`BorderCase.lean`, Section 1 & Section 3)**:
   - **Theorem 4**: two-sided asymptotic equivalence
     $e_n(H_\gamma, \mathrm{INT})^2 \asymp g_n(H_\gamma, L_2)^2 \asymp \frac{1}{n} \sum_{j > n} \gamma_j^2$
     under dyadic weight regularity
     (`Papers.arxiv_2108_11853.asympEq_sq_periodicIntError_and_samplingNumber_of_doubling`),
     and the $\sqrt{\log n}$ gap $a_n(H_\gamma, L_2) \asymp n^{-1/2} \log^{-\beta} n$ versus
     $e_n(H_\gamma, \mathrm{INT}) \asymp g_n(H_\gamma, L_2) \asymp n^{-1/2} \log^{-\beta + 1/2} n$
     for $\beta > 1/2$ (`Papers.arxiv_2108_11853.asympEq_periodicSobolev_of_log_tail`,
     `Papers.arxiv_2108_11853.exists_periodicSobolev_logarithmic_gap`).
6. **Infinite-Trace Lower Bounds (`InfiniteTrace.lean`, Section 4)**:
   - **Lemma 4**: finite-dimensional Walsh–Hadamard RKHS lower bound
     (`Papers.arxiv_2108_11853.exists_finite_rkhs_intQuadError_ge`).
   - **Lemma 5**: infinite-dimensional sequence-space tail extension on $\mathbb{N}$
     (`Papers.arxiv_2108_11853.exists_nat_rkhs_intQuadError_ge`).
   - **Theorem 5 and Theorem 6**: for any nonnegative antitone
     $\sigma \notin \ell_2(\mathbb{N}_0)$ and nonnegative antitone null sequence $\tau$, existence of
     a separable RKHS $H \subset \ell_2(\mathbb{N})$ and unit $h \in \ell_2(\mathbb{N})$ with
     $a_n(H, \ell_2) = \sigma_n$ for all $n$ and
     $g_n(H, \ell_2) \ge e_n(H, \mathrm{INT}_h) \ge \tau_n$ for all sufficiently large $n$
     (`Papers.arxiv_2108_11853.exists_nat_rkhs_eventually_intQuadError_ge`,
     `Papers.arxiv_2108_11853.exists_nat_rkhs_frequently_samplingNumber_ge`,
     `Papers.arxiv_2108_11853.exists_compact_nat_rkhs_eventually_samplingNumber_ge`,
     `Papers.arxiv_2108_11853.infinite_trace_harmonic_log_witness`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_11853.lean` | Top-level umbrella importing all modules of the formalization |
| `Papers/arxiv_2108_11853/RecoverySetup.lean` | Vybíral Schur-product bound, RKHS $L_2$-embedding, $a_n$, $g_n$, $e_n$, and asymptotics |
| `Papers/arxiv_2108_11853/PeriodicSobolev.lean` | Periodic Sobolev spaces $H_\gamma$, Fourier basis, kernel, and singular values |
| `Papers/arxiv_2108_11853/FiniteTraceLower.lean` | Theorem 1, Lemma 1 (with repair and counterexample), Theorem 2, Theorem 3, Lemma 2 |
| `Papers/arxiv_2108_11853/FiniteTraceUpper.lean` | Lemma 3 (with repair and counterexample), Proposition 1, and logarithmic Sobolev tails |
| `Papers/arxiv_2108_11853/BorderCase.lean` | Theorem 4 (doubling-weight equivalence and $\sqrt{\log n}$ sampling gap) |
| `Papers/arxiv_2108_11853/InfiniteTrace.lean` | Lemma 4, Lemma 5, Theorem 5, and Theorem 6 (infinite-trace eventual lower bounds) |
| [Formalization Notes](#formalization-notes) | Compiled statement discrepancies, counterexamples, and repairs |
