# Principal Loading Analysis (`arXiv:2102.09912v1`) — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Jan O. Bauer, *"Correlation Based Principal Loading
Analysis"* (`arXiv:2102.09912v1`), grounded on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix.covToCorr`, `Matrix.IsSortedEigenDecomp`, `ProbabilityTheory.vecCov`,
`ProbabilityTheory.IsVecUncorrelated`, `ProbabilityTheory.pearsonCorr`, `TauCeti.covMatrix`,
`Matrix.sampleCovariance`, and `PaperLib.Analysis.Matrix.DavisKahan`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `CorrPLA.tex`
(`arXiv:2102.09912v1`, Jan O. Bauer, *"Correlation Based Principal Loading Analysis"*). Every
counterexample below is verified under standard Lean axioms in `Papers/arxiv_2102_09912/Errata.lean`
using strictly positive-definite covariance matrices (`Matrix.PosDef`) realized as exact sample
covariances (`Matrix.sampleCovariance`).

### 1. Section 4, Theorem 4.1 (``, L203–210) and Corollary 4.1 (``, L279–282)

- **Compiled statement**: For each $d \in \mathcal{D}$ and $i \neq d$ with
  $\hat{\tilde{\lambda}}_\delta \neq 0$, $|\hat{\tilde{v}}_\delta^{(d)}| \neq 1$, and
  $|\hat{\tilde{v}}_\delta^{(i)}| \neq 0$, there exists $\delta \in \Delta$ such that
  $\partial |\hat{\tilde{v}}_\delta^{(i)}| / \partial \hat{\tilde{\mathrm{Var}}}(X_d) < 0$ and
  $\partial \hat{\tilde{v}}_\delta^{(d)} / \partial \hat{\tilde{\mathrm{Var}}}(X_d) > 0$
  (and Corollary 4.1 asserts the first inequality for all $d^c \notin \mathcal{D}$ without side
  conditions).
- **Statement discrepancies**:
  1. *Eigenvector sign orientation*: The target derivative
     $\partial \hat{\tilde{v}}_\delta^{(d)} / \partial \hat{\tilde{\mathrm{Var}}}(X_d)$ in
     Theorem 4.1 omits absolute values; even at the dominant eigenvalue of
     $\mathbf{A} = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$, choosing the
     valid unit eigenvector $\mathbf{v}_0 = (-1/\sqrt{2}, -1/\sqrt{2})^\top$ yields
     $\partial v_0^{(0)} / \partial \sigma_{00} < 0$ (`erratum_th_derivative_sign_finTwo`).
  2. *Non-dominant eigenindices*: By Rayleigh–Schrödinger perturbation theory
     (`hasDerivAt_simpleEigenpair_diagEntryPerturb`),
     $$\frac{\partial (v_\delta^{(d)})^2}{\partial \sigma_{dd}}
       = 2(v_\delta^{(d)})^2 \sum_{k \neq \delta} \frac{(v_k^{(d)})^2}{\lambda_\delta - \lambda_k}.$$
     When $\Delta$ indexes non-dominant eigenvalues (the trailing eigenvalues typically used for
     PLA), denominators $\lambda_\delta - \lambda_k$ can be negative. On
     $\mathbf{A} = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ with
     $\mathcal{D} = \{0\}$ and $\Delta = \{1\}$, every differentiable branch has
     $\partial |v_1^{(0)}| / \partial \sigma_{00} < 0$ and
     $\partial |v_1^{(1)}| / \partial \sigma_{00} > 0$ (`erratum_th_derivative_nonDominant_finTwo`).
  3. *Individual off-target coordinates in dimension $M \ge 3$*: Even at the strictly dominant
     eigenpair $\delta = 0$, individual coordinates $i \neq d$ can increase in magnitude as
     $\sigma_{dd}$ increases. On $\mathbf{A}_1 = \mathbf{V}\,\mathrm{diag}(10, 9, 1)\,\mathbf{V}^\top$
     with rational orthogonal
     $\mathbf{V} = \frac{1}{3}\bigl(\begin{smallmatrix} 2 & 1 & 2 \\ 1 & 2 & -2 \\ 2 & -2 & -1 \end{smallmatrix}\bigr)$
     and $\mathcal{D} = \{0\}$, **every** $\delta \in \{0, 1, 2\}$ (including $\delta = 0$) violates
     both Theorem 4.1 and Corollary 4.1 (`erratum_th_and_co_derivative_finThree`).
- **Amended formalization (`Papers/arxiv_2102_09912/CovarianceScaling.lean`)**:
  - At any strictly dominant simple eigenpair with $0 < |v_0^{(d)}| < 1$, `(w t d) ^ 2` and
    `|w t d|` strictly increase (`w t d` strictly increases when `0 < v_0^{(d)}`), the aggregate
    off-target squared sum $\sum_{i \neq d} (w_t^{(i)})^2$ strictly decreases, and at least one
    coordinate $i \neq d$ has decreasing magnitude (`dominantEigenpair_target_deriv_pos`).
  - For $M = 2$ at the dominant eigenpair, all coordinatewise inequalities hold
    (`twoByTwo_dominantEigenpair_deriv`).
  - Globally across all $t_1 < t_2$ (without simplicity hypotheses), the dominant squared loading
    $(V_0^{(d)})^2$ is monotone nondecreasing (`dominantEigenvector_sq_mono`) and converges to
    $1$ as $t \to +\infty$ or $c \to +\infty$, while off-target components converge to $0$
    (`tendsto_dominantEigenvector_diagEntryPerturb`, `tendsto_dominantEigenvector_multScaleCov`).

### 2. Section 4, Corollary 4.2 (``, L295–298)

- **Compiled statement**: For each $d \in \mathcal{D}$, there exists $\delta \in \Delta$ such that
  $\partial |\hat{\tilde{v}}_i^{(d)}| / \partial \hat{\tilde{\mathrm{Var}}}(X_d) < 0$ for all
  $i \neq \delta$.
- **Note**: Fails at non-dominant $\Delta = \{1\}$ in $M = 2$
  (`erratum_th_derivative_nonDominant_finTwo`), and fails for **every** $\delta \in \{0, 1, 2\}$ in
  $M = 3$ on $\mathbf{A}_2 = \mathbf{V}\,\mathrm{diag}(10, 4, 3)\,\mathbf{V}^\top$ with the same
  rational orthogonal $\mathbf{V}$ and $\mathcal{D} = \{0\}$, where both $k = 0$ and $k = 1$
  satisfy $\partial |v_k^{(0)}| / \partial \sigma_{00} > 0$ (`erratum_co_derivative2_finThree`).
- **Amended formalization (`Papers/arxiv_2102_09912/CovarianceScaling.lean`)**: The aggregate sum
  $\sum_{k \neq i_0} (w_k(t)^{(d)})^2$ over all non-dominant eigenvectors strictly decreases at
  $t = 0$ (`dominantEigenpair_row_offDiag_sum_deriv_neg`), and in $M = 2$ the individual
  derivative holds at the dominant eigenpair (`twoByTwo_dominantEigenpair_deriv`).

### 3. Section 4, Proof of Theorem 4.1, Case II (L256–265)

- **Compiled claim**: When $p_{\delta d} = 0$, the proof concludes
  $\partial |\hat{\tilde{v}}_\delta^{(d)}| / \partial \hat{\tilde{\mathrm{Var}}}(X_d) = |\hat{\tilde{v}}_\delta^{(d)}| / |\hat{\tilde{\lambda}}_\delta| > 0$
  and $\partial |\hat{\tilde{v}}_\delta^{(i)}| / \partial \hat{\tilde{\mathrm{Var}}}(X_d) < 0$ for
  $i \neq d$.
- **Note**: By Hellmann–Feynman (`hasDerivAt_simpleEigenpair_diagEntryPerturb`),
  $p_{\delta d} = \partial \lambda_\delta / \partial \sigma_{dd} = (v_\delta^{(d)})^2$, so
  $p_{\delta d} = 0$ forces $v_\delta^{(d)} = 0$. Consequently
  $|v_\delta^{(d)}| / |\lambda_\delta| = 0$, the eigenvector remains constant under
  `diagEntryPerturb A d t`, and all coordinate derivatives vanish (`caseTwo_zero_deriv_of_vanishing_eigenSlope`,
  refuted on a two-block $3 \times 3$ positive-definite sample covariance in
  `erratum_caseTwo_vanishing_deriv_finThree`).

### 4. Section 7, Theorem 7.1 (``, L410–413)

- **Compiled statement**: Displays
  $\frac{2^{3/2}\|\mathbf{E} + \mathbf{H}_N\|_F}{\min(\lambda_{j-1}-\lambda_j, \lambda_j-\lambda_{j+1})} < \tau \implies \|\bm{\varepsilon}_j + \bm{\eta}_{j|N}\|_\infty < \tau$
  without explicitly stating an eigenvector sign-alignment condition
  $\hat{\tilde{\mathbf{v}}}_j^\top \mathbf{v}_j \ge 0$ (or a sign factor $s \in \{1, -1\}$) from
  Yu, Wang, and Samworth (2015, Corollary 1), nor explicitly assuming distinct/separated eigenvalues
  ($\min(\lambda_{j-1}-\lambda_j, \lambda_j-\lambda_{j+1}) > 0$, noted on L417 for $\bm{\mathrm{P}}$).
- **Counterexample**: On $\bm{\Sigma} = \mathrm{diag}(4, 1)$ with $\mathbf{E} = \mathbf{H}_N = \mathbf{0}$,
  $\mathbf{V} = \mathbf{I}_2$, and $\hat{\tilde{\mathbf{V}}} = \mathrm{diag}(-1, 1)$, the spectral
  gap is $3 > 0$ and the bound hypothesis holds strictly ($0 < 1/2$), while
  $\|\bm{\varepsilon}_0 + \bm{\eta}_{0|N}\|_\infty = 2$ (`erratum_th_kahan_sign_alignment_finTwo`).
- **Amended formalizations (`Papers/arxiv_2102_09912/PerturbationThreshold.lean`)**: Both the
  sign-aligned version (`thm_kahan_covariance_ennreal`, assuming
  `0 ≤ VtildeHat.col j ⬝ᵥ V.col j` and `0 < eigenNeighborGap lam j`) and the sign-free
  version (`thm_kahan_covariance_exists_sign`, concluding `∃ s ∈ {1, -1}, ...` under
  `0 < eigenNeighborGap lam j`) are proved, together with unconditional sign-free PLA Step 1
  guarantees (`plaCov_offBlockSmall_of_kahan`, `plaCor_offBlockSmall_of_kahan`,
  `plaCorScale_offBlockSmall_of_kahan`).

## Source & Attribution

- **Title**: *Correlation Based Principal Loading Analysis*
- **Author(s)**: Jan O. Bauer
- **Copyright**: Copyright © 2021 Jan O. Bauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09912 (`arXiv:2102.09912v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every formalized definition, theorem, lemma, corollary, and counterexample in
  `Papers.arxiv_2102_09912` (and the supporting leaf `PaperLib.Analysis.Matrix.DavisKahan`)
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero external `megatheorem` axioms.
- **Compiled Scope (`arXiv:2102.09912v1`)**:
  - **Section 2 (`s:setup`)**: perturbed population/sample covariances ($\tilde{\bm{\Sigma}}$,
    $\hat{\tilde{\bm{\Sigma}}}$), sparse perturbations, sorted eigendecompositions,
    $\varepsilon$-uncorrelatedness (Definition 2.1), and discard/block index partitions.
  - **Section 3 (`s:PLA`)**: PLA and PCA explained-variance shares (`eq:ExpVarPLA1`,
    `eq:ExpVarPCA`), $\tau = 0$ equivalence and $\tau^2$ perturbation bound, population variance
    quadratic forms on `ProbabilityTheory.vecCov` and `TauCeti.covMatrix`, Weyl eigenvalue
    stability, block-diagonal eigenstructure (`eq:blockeigenstructure`), permutation reindexing,
    and Algorithm 3.1 (`alg:PLAcov`).
  - **Section 4 (`s:CovPLA`)**: $C^n$/$C^\omega$ simple-eigenpair perturbation via the Implicit
    Function Theorem, Hellmann–Feynman / Rayleigh–Schrödinger formulas (`eq:trace`,
    `eq:lambdachange`), Case II zero-derivative characterization, repaired dominant-eigenpair,
    aggregate-sum, and $2 \times 2$ derivative theorems (`th:derivative`, `co:derivative`,
    `co:derivative2`), global Rayleigh monotonicity, and asymptotic limits
    $\mathrm{Var}(X_d) \to +\infty$ under both additive variance increase and multiplicative
    variable rescaling.
  - **Sections 5–6 (`s:CorrPLA`, `s:rescaledeigenvectors`)**: positive diagonal scale invariance
    of `Matrix.covToCorr` and `ProbabilityTheory.pearsonCorr`, correlation block-trace collapse
    $\kappa_l / M$, Algorithm 5.1 (`alg:PLAcor`), max-entry eigenvector rescaling (`vecMaxAbs`,
    `rescaledEigenvector`, `rescaleCols`), and Algorithm 6.1 (`alg:PLAcorscale`).
  - **Section 7 (`s:simulation`, Theorem 7.1 `th:Kahan`)**: Yu–Wang–Samworth (2015, Corollary 1)
    one-dimensional Davis–Kahan bounds in `PaperLib.Analysis.Matrix.DavisKahan`, infinite-gap
    `ENNReal` perturbation bounds (sign-aligned and sign-free `∃ s ∈ {1, -1}` forms),
    correlation-matrix analogue, and unconditional Step 1 block-drop guarantees for Algorithms
    3.1, 5.1, and 6.1.
  - **Statement Discrepancies**: Unrestricted coordinatewise sign claims in Section 4 (`th:derivative`,
    `co:derivative`, `co:derivative2`, and Case II) and the un-aligned sign display in Theorem 7.1
    (`th:Kahan`) do not hold in general; genuine-carrier counterexamples are verified in
    `Papers/arxiv_2102_09912/Errata.lean` and summarized in `## Formalization Notes`.
  - **Non-Theorem Empirical Tables**: The Monte Carlo simulation study and Appendix A lookup
    tables (`tab:alphavariable`, `tab:alphablock` in `CorrPLA.tex`) report empirical simulation
    type-I error frequencies rather than mathematical theorems and are outside the formal theorem
    scope.

## Module Map

- `Papers/arxiv_2102_09912.lean` — Root umbrella module importing all paper submodules.
- `Papers/arxiv_2102_09912/Defs.lean` — Perturbed covariance setup, canonical sample/correlation
  bridges, $\varepsilon$-uncorrelatedness, and block partitions.
- `Papers/arxiv_2102_09912/PrincipalLoading.lean` — Explained variance, quadratic forms, Weyl
  stability, block-diagonal eigenstructure, and Algorithm 3.1.
- `Papers/arxiv_2102_09912/CorrelationPLA.lean` — Correlation scale invariance, block explained
  variance collapse, Algorithm 5.1, max-rescaled eigenvectors, and Algorithm 6.1.
- `Papers/arxiv_2102_09912/CovarianceScaling.lean` — Smooth simple-eigenpair perturbation,
  repaired Section 4 derivative theorems, global Rayleigh monotonicity, and asymptotic limits.
- `Papers/arxiv_2102_09912/PerturbationThreshold.lean` — Section 7 Davis–Kahan perturbation
  thresholds (`th:Kahan`) for covariance, correlation, and max-rescaled eigenvectors.
- `Papers/arxiv_2102_09912/Errata.lean` — Strictly positive-definite sample-covariance
  counterexamples to the discrepant Section 4 and Section 7 statements.
- `PaperLib/Analysis/Matrix/DavisKahan.lean` — Paper-independent one-dimensional symmetric
  Davis–Kahan theorem (Yu–Wang–Samworth 2015, Corollary 1) and `ENNReal` neighbor spectral gaps.
