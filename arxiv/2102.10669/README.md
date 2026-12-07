# Autocovariance Estimation in the Presence of Changepoints (`arXiv:2102.10669v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sections 2–4 of *"Autocovariance Estimation in the Presence of Changepoints"* (`arXiv:2102.10669v2`), proving the Yule–Walker difference algebraic theory, changepoint-robust weak consistency, and repaired asymptotic normality theorems strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below cite `arxiv_temp.tex` (`arXiv:2102.10669v2`, *Autocovariance Estimation in the Presence of Changepoints* by Colin Gallagher, Rebecca Killick, Robert Lund, and Xueheng Shi).

---

### 1. Schur-Complement Sign Discrepancy (``, Section 3, lines 214–232)

**Source statement.** After defining $\mathbf{c}^\top = \bigl(-\frac{1}{2}, -(\frac{1}{2} + \rho_d(1)), \dots, -(\frac{1}{2} + \sum_{j=1}^{p-2}\rho_d(j))\bigr)$ (lines 209–211) and solving for $(\phi_2, \dots, \phi_p)^\top = \mathbf{A}^{-1}(\mathbf{r}_2 - \phi_1\mathbf{r}_1)$ (``, lines 203–207), equation `` (lines 213–232) writes
$$\phi_1\Bigl[\frac{1}{2} + \mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_1\Bigr] = \rho_d(1) + \frac{1}{2} + \mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_2,$$
where $\mathbf{r}_1 = (\rho_d(1), \dots, \rho_d(p-1))^\top$ and $\mathbf{r}_2 = (\rho_d(2), \dots, \rho_d(p))^\top$.

**Discrepancy.** Because $\mathbf{c}^\top$ already incorporates the minus signs of row $0$ of $\mathbf{M}$ (``, line 181), substituting `` into $\frac{1}{2}\phi_1 + \mathbf{c}^\top(\phi_2, \dots, \phi_p)^\top = \rho_d(1) + \frac{1}{2}$ yields
$$\phi_1\Bigl[\frac{1}{2} - \mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_1\Bigr] = \rho_d(1) + \frac{1}{2} - \mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_2.$$
Both $\mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_1$ and $\mathbf{c}^\top\mathbf{A}^{-1}\mathbf{r}_2$ enter with minus signs, not plus signs.

**Counterexample and repair.** `Papers.arxiv_2102_10669.erratum_sol2_sign_counterexample` (`ErrataCounterexamples.lean`) exhibits the causal $\mathrm{AR}(2)$ autocorrelation sequence with $\boldsymbol{\phi} = (1/2, 1/4)^\top$ (`ar2DiffCorrSample`, satisfying $\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$ and $\det(\mathbf{A}) = 1 \neq 0$), for which the source's `+` formula fails strictly (`11/32 ≠ 3/32`). The corrected equivalence and scalar equation are proved in `yuleWalkerDiffMatrix_mulVec_iff_schur` and `yuleWalker_schur_head_eq` (`YuleWalkerAlgebra.lean`).

---

### 2. Innovation-Variance Lag Discrepancy (``, Section 3, lines 254–262)

**Source statement.** Multiplying equation `(b)` (`d_t = \sum_{j=1}^p \phi_j d_{t-j} + Z_t - Z_{t-1}`) by $d_{t-1}$ and taking expectations, lines 256 and 261 (``) state
$$\sigma^2 = \Bigl(\sum_{j=1}^p \phi_j \gamma_d(j - 1)\Bigr) - \gamma_d(0), \qquad \hat{\sigma}^2 = \Bigl(\sum_{j=1}^p \hat{\phi}_j \hat{\gamma}_d(j - 1)\Bigr) - \hat{\gamma}_d(0).$$

**Discrepancy.** Multiplying `(b)` by $d_{t-1}$ gives $\gamma_d(1) = \mathbb{E}[d_t d_{t-1}]$ on the left-hand side (not $\gamma_d(0)$), while $\mathbb{E}[(Z_t - Z_{t-1}) d_{t-1}] = -\mathbb{E}[Z_{t-1}(\epsilon_{t-1} - \epsilon_{t-2})] = -\sigma^2$ on the right-hand side. Solving for $\sigma^2$ therefore yields
$$\sigma^2 = \Bigl(\sum_{j=1}^p \phi_j \gamma_d(j - 1)\Bigr) - \gamma_d(1), \qquad \hat{\sigma}^2 = \Bigl(\sum_{j=1}^p \hat{\phi}_j \hat{\gamma}_d(j - 1)\Bigr) - \hat{\gamma}_d(1).$$

**Counterexamples and repair.**
- `erratum_varestimate_pop_counterexample` (`ErrataCounterexamples.lean`): for unit-variance white noise ($p = 1$, $\phi_1 = 0$, $\sigma^2 = 1$, $\gamma_d(0) = 2$, $\gamma_d(1) = -1$), subtracting $\gamma_d(1)$ gives $\sigma^2 = 1$, whereas subtracting $\gamma_d(0)$ yields $-2 < 0$.
- `erratum_varestimate_sample_counterexample` (`ErrataCounterexamples.lean`): on the 4-point trajectory `fourPointSample` ($x_1 = 0, x_2 = 1, x_3 = -1, x_4 = 0$, $p = 1$), `repairedSigmaSqEstimator 1 fourPointSample 4 > 0` while `paperSigmaSqEstimator 1 fourPointSample 4 < 0`.
- Repaired derivations and weak consistency are proved in `autocovariance_diffSeries_one_eq_of_arDiff`, `repairedSigmaSq_eq` (`YuleWalkerAlgebra.lean`), `tendstoInMeasure_repairedSigmaSqEstimator` (`ChangepointConsistency.lean`), and `tendstoInMeasure_repairedSigmaSqEstimator_ar` (`Consistency.lean`).

---

### 3. Assumption A.2 Changepoint Rate (`m(n) = O(\sqrt{n})` vs. `o(\sqrt{n})`, Section 4, lines 270, 312–316)

**Source statement.** Line 270 states Assumption A.2 as $m(n) = O(\sqrt{n})$.

**Discrepancy.** In the proof of Theorem 1 (lines 312–316), the bound $\sqrt{N}\lvert \hat{\gamma}_d(h) - \tilde{\gamma}_d(h)\rvert \le \frac{m}{\sqrt{N}} [\cdots]$ requires $N^{-1/2} m(N) \to 0$ as $N \to \infty$, i.e., $m(N) = o(\sqrt{N})$. If only $m(N) = O(\sqrt{N})$ holds, then $\frac{m(N)}{\sqrt{N}}$ need not vanish and changepoints can shift the $\sqrt{N}$-scaled asymptotic distribution.

**Counterexample and repair.** `erratum_assumption_a2_counterexample` (`ErrataCounterexamples.lean`) shows that $m(N) = \lfloor \sqrt{N} \rfloor$ satisfies $0 \le m(N) \le \sqrt{N}$ for all $N \ge 1$ yet $m(N)/\sqrt{N} \not\to 0$. All asymptotic theorems (`tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov`, `repairedTheorem1_causalLinearProcess`, `repairedTheorem1_causalARMA`, `repairedTheorem1`, and `repairedCorollary1`) assume $m(N)/\sqrt{N} \to 0$.

---

### 4. Theorem 1 Delta-Method Jacobian (``, Section 4, lines 274–301, 318–323)

**Source statement.** Theorem 1 (``, lines 274–301) states that $\sqrt{N}(\hat{\rho}_d(1) - \rho_d(1), \dots, \hat{\rho}_d(k) - \rho_d(k))^\top \xrightarrow{d} \mathcal{N}_k(\mathbf{0}, \mathbf{B}\mathbf{W}\mathbf{B}^\top)$ with a $k \times k$ tridiagonal matrix
$$\mathbf{B} = \frac{1}{2(1-\rho(1))} \begin{bmatrix} 2 & -1 & 0 & \cdots & 0 \\ -1 & 2 & -1 & \cdots & 0 \\ \vdots & & \ddots & & \vdots \\ 0 & 0 & 0 & \cdots & -1 \end{bmatrix}.$$
(Also note a minor textual mismatch: line 272 introduces Theorem 1 for general $\mathrm{ARMA}(p, q)$ errors, whereas line 276 writes $\{\epsilon_t\}$ satisfying ``.)

**Discrepancy.** Because $\rho_d(h) = \frac{-\rho(h-1) + 2\rho(h) - \rho(h+1)}{2(1 - \rho(1))}$ depends on $(\rho(1), \dots, \rho(k + 1))$ via both numerator and denominator, applying the multivariate delta method to $\sqrt{N}(\hat{\boldsymbol{\rho}}_{k+1} - \boldsymbol{\rho}_{k+1})$ produces a $k \times (k + 1)$ Jacobian $\mathbf{J}$ multiplying the $(k + 1) \times (k + 1)$ Bartlett autocorrelation matrix $\mathbf{W}_{k+1}$:
1. differentiating the denominator $2(1 - \rho(1))$ adds $2\rho_d(h) / (2(1 - \rho(1)))$ to column $1$ for every row $h = 1, \dots, k$, and
2. $\rho_d(k)$ depends on $\rho(k + 1)$, contributing column $k + 1$ with entry $-1/(2(1-\rho(1)))$ in row $k$.

**Counterexample and repair.** `erratum_theorem1_jacobian_counterexample` (`ErrataCounterexamples.lean`) evaluates the causal $\mathrm{AR}(1)$ correlation sequence $\rho(h) = (1/2)^{|h|}$ at $k = 2$, showing `paperTheorem1B 2 ρ₁ 0 0 = 2 ≠ 3/2 = repairedTheorem1J 2 ρ 0 0` and non-zero column-`3` entry `repairedTheorem1J 2 ρ 1 2 = -1`, and shows for unit-variance white noise at $k = 1$ that $\mathbf{B}\mathbf{W}_1\mathbf{B}^\top = [1] \neq [1/2] = \mathbf{J}\mathbf{W}_2\mathbf{J}^\top$. Amended Theorem 1 is proved in `Asymptotics.lean` for general $\ell^1$ causal linear processes (`repairedTheorem1_causalLinearProcess`), causal $\mathrm{ARMA}(p, q)$ errors (`repairedTheorem1_causalARMA`), and causal $\mathrm{AR}(p)$ errors (`repairedTheorem1`).

---

### 5. Corollary 1 (``) Asymptotic Covariance (Section 4, lines 325–343)

**Source statement.** Corollary 1 (``, line 340) gives the asymptotic covariance matrix of $\sqrt{N}(\hat{\boldsymbol{\phi}}_N - \boldsymbol{\phi})$ as $\boldsymbol{\Sigma} = \mathbf{M}\mathbf{B}\mathbf{W}\mathbf{M}\mathbf{B}^\top$.

**Discrepancies.**
1. **Inverted factor ($\mathbf{M}$ vs. $\mathbf{M}^{-1}$):** Since $\hat{\boldsymbol{\phi}} = \hat{\mathbf{M}}^{-1}\hat{\boldsymbol{\rho}}_d$, the leading linear factor is $\mathbf{M}^{-1}$, not $\mathbf{M}$.
2. **Dimension mismatch ($p \ge 2$):** $\mathbf{M}\mathbf{B}\mathbf{W}\mathbf{M}\mathbf{B}^\top$ is not matrix-conformable with $\mathbf{W}$ for general dimensions and conjugates asymmetrically rather than $(\mathbf{M}^{-1}\mathbf{B})\mathbf{W}(\mathbf{M}^{-1}\mathbf{B})^\top$.
3. **Omitted Jacobian factor $\mathbf{D}$ from randomness of $\hat{\mathbf{M}}$:** Although $\hat{\mathbf{M}} \xrightarrow{P} \mathbf{M}$, writing $\hat{\mathbf{M}}(\hat{\boldsymbol{\phi}} - \boldsymbol{\phi}) = (\hat{\boldsymbol{\rho}}_d - \boldsymbol{\rho}_d) - (\hat{\mathbf{M}} - \mathbf{M})\boldsymbol{\phi}$ shows that $\hat{\mathbf{M}} - \mathbf{M}$ is linear in $\hat{\boldsymbol{\rho}}_d - \boldsymbol{\rho}_d$ of order $O_P(N^{-1/2})$ and cannot be dropped when scaling by $\sqrt{N}$. The exact linear map $\mathbf{r}_d \mapsto (\boldsymbol{\rho}_d(\mathbf{r}_d) - \mathbf{M}(\mathbf{r}_d)\boldsymbol{\phi})$ has $p \times p$ Jacobian $\mathbf{D} = \text{repairedCor1D}(p, \boldsymbol{\phi})$, giving the repaired limiting covariance
$$\boldsymbol{\Sigma}_{\mathrm{rep}} = (\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top.$$
Only for $p = 1$ does $\mathbf{D} = \mathbf{I}_1$; for $p = 2$, $\mathbf{D} = \begin{pmatrix} 1 & 0 \\ -\phi_1 & 1 \end{pmatrix}$.

**Counterexamples and repair.** `erratum_corollary1_p1_counterexample` (`ErrataCounterexamples.lean`) shows for $p = 1$ white noise ($\rho_d(1) = -1/2$, $\mathbf{M} = [1/2]$) that $\mathbf{M}$ vs. $\mathbf{M}^{-1}$ differs by a factor of $16$ (`1/4` vs. `4`). `erratum_corollary1_p2_jacobian_counterexample` shows for $p = 2$, $\boldsymbol{\phi} = (1/2, 1/4)^\top$ that the exact increment has $\mathbf{D} = \begin{pmatrix} 1 & 0 \\ -1/2 & 1 \end{pmatrix} \neq \mathbf{I}_2$. Amended Corollary 1 (`repairedCorollary1`) and nontrivial $\mathrm{AR}(1)$ and $\mathrm{AR}(2)$ asymptotic witnesses are proved in `CorollaryAsymptotics.lean`.

---

### 6. Minor Indexing Notes (Formalized Uniformly)

1. **Sample difference range (``, Section 3, lines 245–248):** Lines 245–248 display the numerator over $t = 2, \dots, N - h$ while writing $\sum_{t=1}^N (d_t - \bar{d})^2$ in the denominator and $\bar{d} = (N-1)^{-1}\sum_{t=1}^{N-1} d_t$ even though $\{X_t\}_{t=1}^N$ defines $N - 1$ first differences $d_2, \dots, d_N$ (matching $\tilde{\gamma}_d(h)$ in line 307 summing $t = 2, \dots, N - h$ divided by $N$). `Model.lean` uses the observable range $t \in \{2, \dots, N - h\}$ uniformly for all $h \ge 0$ (including $h = 0$) in `sampleDiffMean` and `sampleDiffCov`.
2. **Changepoint jump indicator subscript (`` proof, Section 4, line 303):** Line 303 writes $\delta_t = (\mu_k - \mu_{k-1}) I_{t = \tau_{k+1}}$, a subscript typo for $I_{t = \tau_k + 1}$ under the segment specification on lines 97–101. `ChangepointConsistency.lean` (`changepointJump_at_changepoint`) formalizes the indicator at $t = \tau_k + 1$.

## Source & Attribution

- **Title**: *Autocovariance Estimation in the Presence of Changepoints*
- **Author(s)**: Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi
- **Copyright**: Copyright © 2021 Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10669 (`arXiv:2102.10669`, formalized from `arXiv:2102.10669v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, moment derivations, invertibility proofs, consistency theorems, and asymptotic normality results from Sections 2–4 (``, ``, ``, ``, ``, ``, ``, ``, ``, repaired ``, ``, repaired ``, Assumption A.1 and amended Assumption A.2, amended Theorem 1 `` including the $\mathrm{ARMA}(p,q)$ remark, and amended Corollary 1 ``) are formalized inside `namespace Papers.arxiv_2102_10669`.
- **Source statement repairs**: Five literal statement discrepancies in `arXiv:2102.10669v2` are amended in the main theorems and substantiated by explicit compiling counterexamples in `Papers.arxiv_2102_10669.ErrataCounterexamples`; see `## Formalization Notes` for details.
- **Empirical sections outside theorem scope**: Sections 5 (*A Simulation Study*) and 6 (*Applications*: Monte Carlo evaluations of WBS/PELT and the NOAA New Bedford precipitation data study) are empirical numerical studies with no formal mathematical theorems to prove and are outside the formalization scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2102_10669.lean` | Umbrella module re-exporting all seven paper modules |
| `Papers/arxiv_2102_10669/Model.lean` | Segment index, `meanShiftProcess`, `diffSeries`, sample moments (`sampleDiffMean`, `sampleDiffCov`, `sampleDiffCorr`), `yuleWalkerDiffMatrix`, `yuleWalkerDiffEstimator`, `repairedSigmaSqEstimator`, `chakarAR1Estimator` |
| `Papers/arxiv_2102_10669/YuleWalkerAlgebra.lean` | Difference autocovariance identities, `yuleWalkerDiffMatrix_mulVec_eq_rhs`, lower-triangular symmetrization invertibility (`isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz`), repaired Schur-complement reduction (`yuleWalker_schur_head_eq`), repaired variance identity (`repairedSigmaSq_eq`) |
| `Papers/arxiv_2102_10669/ChangepointConsistency.lean` | Jump decomposition (`changepointJump`), quantitative $L^1$ bounds on $\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)$ under $m(N)/N \to 0$ and $m(N)/\sqrt{N} \to 0$, and conditional weak consistency |
| `Papers/arxiv_2102_10669/Consistency.lean` | Unconditional weak consistency for causal $\mathrm{AR}(p)$ changepoint processes (`tendstoInMeasure_sampleDiffCorr_ar`, `tendstoInMeasure_yuleWalkerDiffEstimator_ar`, `tendstoInMeasure_repairedSigmaSqEstimator_ar`) and $O_{L^1}(N^{-1/2})$ boundary equivalence to `linearSampleAutocov` |
| `Papers/arxiv_2102_10669/ErrataCounterexamples.lean` | Explicit compiling counterexamples (`erratum_sol2_sign_counterexample`, `erratum_varestimate_pop_counterexample`, `erratum_varestimate_sample_counterexample`, `erratum_assumption_a2_counterexample`, `erratum_theorem1_jacobian_counterexample`, `erratum_corollary1_p1_counterexample`, `erratum_corollary1_p2_jacobian_counterexample`) |
| `Papers/arxiv_2102_10669/Asymptotics.lean` | Amended Theorem 1 (`repairedTheorem1_causalLinearProcess`, `repairedTheorem1_causalARMA`, `repairedTheorem1`) via Bartlett autocorrelation CLT, multivariate delta method, and Polya/Slutsky |
| `Papers/arxiv_2102_10669/CorollaryAsymptotics.lean` | Exact Yule–Walker residual Jacobian `repairedCor1D`, repaired covariance `repairedCorollary1Cov`, amended Corollary 1 (`repairedCorollary1`), and joint nontrivial $\mathrm{AR}(1)$ / $\mathrm{AR}(2)$ witnesses on $\mathbb{Z} \to \mathrm{Bool}$ |

### Companion Reusable `PaperLib` Modules

Supporting time-series and dependent-CLT infrastructure (proved from first principles under standard Lean axioms) lives in:
- `PaperLib.Probability.CentralLimitTheorem.{MDependentProcess,MDependentCLT,MultivariateMDependent}`
- `PaperLib.Statistics.TimeSeries.{CausalARMA,CausalARMAToeplitz,BartlettCLT,SampleAutocovarianceConsistency,SampleAutocovarianceCLT,SampleAutocorrelationCLT}`

## Verification

Verified on a frozen commit using:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2102_10669'`
- `lake exe axioms --module 'Papers.arxiv_2102_10669'`
