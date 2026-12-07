# Consensus-Based Distributed Estimation in the Presence of Heterogeneous, Time-Invariant Delays

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammadreza Doostmohammadian, Usman A. Khan, Mohammad Pirani, and
Themistoklis Charalambous, *Consensus-Based Distributed Estimation in the Presence of
Heterogeneous, Time-Invariant Delays* (`arXiv:2104.00394v2`).

## Formalization Notes

The notes below record mathematical subtleties and statement discrepancies identified while
formalizing `dist_delay12.tex` (`arXiv:2104.00394v2`), pairing compiling Lean 4 counterexamples on
the unwarped definitions with sharp mathematical theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Indexing and Delayed Process-Noise Terms in the Estimator and Augmented State Recursions (Eqs. (5), (12), (13))

1. **Source location**: `dist_delay12.tex` (`arXiv:2104.00394v2`),
   Section III:
   - Eq. (5) (line 163):
     $$\widehat{\mathbf{x}}^i_{k|k-1} = p_{ii} A \widehat{\mathbf{x}}^i_{k-1|k-1} + \sum_{j \in \mathcal{N}_i} \sum_{r=0}^{\overline{\tau}} p_{ij} A^{r+1} \widehat{\mathbf{x}}^j_{k-r|k-r} \mathbf{I}_{k-r,ij}(r).$$
   - Augmented state and noise definitions (lines 216–220):
     $\underline{\boldsymbol{\nu}}_k = \mathbf{b}_i^{\overline{\tau}+1} \otimes \widetilde{\boldsymbol{\nu}}_k$
     and $\underline{\mathbf{x}}_k = \overline{PA}\, \underline{\mathbf{x}}_{k-1} + \underline{\boldsymbol{\nu}}_k$.

2. **Note**:
   - In Eq. (5), the delayed neighbor posterior state is indexed at $k - r \mid k - r$ rather than $k - r - 1 \mid k - r - 1$: at $r = 0$ this references the simultaneous posterior $\widehat{\mathbf{x}}^j_{k|k}$ before the measurement update Eq. (6), and for general $r$ it disagrees with the top block row of the augmented recursion Eq. (8), $\underline{\widehat{\mathbf{x}}}_{k|k-1} = \overline{PA}\,\underline{\widehat{\mathbf{x}}}_{k-1|k-1}$, which multiplies $\widehat{\mathbf{x}}_{k-1-r|k-1-r}$ by $P_r \otimes A^{r+1}$. In addition, because $p_{ii} A \widehat{\mathbf{x}}^i_{k-1|k-1}$ is written outside the sum over $j \in \mathcal{N}_i$, matching Eq. (8) requires $\mathcal{N}_i = \{j \neq i \mid (j,i) \in \mathcal{E}\}$ rather than $\{j \mid (j,i) \in \mathcal{E}\}$ (line 155).
   - In line 218, $\mathbf{b}_i^{\overline{\tau}+1}$ is a typographical slip for $\mathbf{b}_1^{\overline{\tau}+1}$ (used in Eqs. (9) and (13)). Moreover, in line 220, expanding $\mathbf{x}_k$ in terms of $\mathbf{x}_{k-1-r}$ along $\mathbf{x}_t = A \mathbf{x}_{t-1} + \boldsymbol{\nu}_t$ gives $\mathbf{x}_k = A^{r+1} \mathbf{x}_{k-1-r} + \sum_{s=0}^r A^s \boldsymbol{\nu}_{k-s}$. Consequently, $\underline{\mathbf{x}}_k = \overline{PA}\,\underline{\mathbf{x}}_{k-1} + \underline{\boldsymbol{\nu}}_k$ holds identically in the noiseless dynamics ($\boldsymbol{\nu}_k = 0$), whereas when $\boldsymbol{\nu}_k \neq 0$ the block-$0$ difference $\mathbf{1}_N \otimes \mathbf{x}_k - \sum_{r=0}^{\overline{\tau}} (P_r \otimes A^{r+1})(\mathbf{1}_N \otimes \mathbf{x}_{k-1-r})$ equals $\mathbf{1}_N \otimes \boldsymbol{\nu}_k + \sum_{r=1}^{\overline{\tau}} (P_r \mathbf{1}_N) \otimes \sum_{s=1}^r A^s \boldsymbol{\nu}_{k-s}$.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2104_00394.exists_counterexample_noisy_augState_step`
     (`Papers/arxiv_2104_00394/DistributedEstimator.lean`).

4. **Sharp mathematical theorems**:
   - `Papers.arxiv_2104_00394.localAprioriUpdate_eq_sum_delaySplitMatrix`,
     `Papers.arxiv_2104_00394.stackWindow_estimator_step`,
     `Papers.arxiv_2104_00394.augError_step_noiseless`,
     `Papers.arxiv_2104_00394.delayFreeError_step_noiseless`, and
     `Papers.arxiv_2104_00394.augState_step_noisy`
     (`Papers/arxiv_2104_00394/DistributedEstimator.lean`).

---

### 2. Necessity of the Structural Qualifier in Lemma 1

1. **Source location**: `dist_delay12.tex` (`arXiv:2104.00394v2`),
   Section III, Lemma 1 (lines 259–264) and Section III.D, item 2 (lines 325–326):
   > Given a full-rank matrix $A$ and output matrix $C$, following Assumption 1 and Remark 1, the pair $(P \otimes A, \overline{D}_C)$ is (structurally) observable if the matrix $P$ is irreducible.

2. **Note**:
   - Lemma 1 includes the parenthetical qualifier *(structurally)*, and Section III.D item 2 explains that observability holds generically for almost all non-zero consensus weights on a strongly connected self-damped network. Without generic weight perturbation, specific symmetric row-stochastic matrices $P$ can fail pointwise observability due to eigenvalue multiplicity: for $N = 3$, $n = 1$, $P_{ij} = 1/3$, $A = 2 I_1$, and $C = (1, 0, 0)^\top$, $(A, C)$ is globally observable with $\det A \neq 0$, yet $x = (0, 1, -1)^\top$ satisfies $(P \otimes A) x = 0$ and $\overline{D}_C x = 0$.
   - Conversely, via structured perturbation along directed spanning trees into Sensor 0 followed by Perron–Frobenius similarity scaling $P_{ij} = W_{ij} u_j / (r u_i)$, every strongly connected self-damped digraph admits row-stochastic realizations making $(P \otimes A, \overline{D}_C)$ observable, and the observable weights form a Zariski-open dense subset with at most finitely many exceptional affine parameters along any line to an observable realization.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2104_00394.exists_counterexample_lem1_unperturbed_consensus`
     (`Papers/arxiv_2104_00394/Counterexamples.lean`).

4. **Sharp mathematical theorems**:
   - `Papers.arxiv_2104_00394.exists_structuredMatrices_isObservable`
     (`Papers/arxiv_2104_00394/StructuralPerturbation.lean`),
     `Papers.arxiv_2104_00394.exists_structuredMatrices_rowStochastic_isObservable`,
     `Papers.arxiv_2104_00394.exists_zariski_dense_observable_weights`,
     `Papers.arxiv_2104_00394.isStructurallyObservable_kronecker_of_isIrreducible`, and
     `Papers.arxiv_2104_00394.exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible`
     (`Papers/arxiv_2104_00394/StructuralObservability.lean`).

---

### 3. Block-Diagonal Gain Constraint in Corollary 1

1. **Source location**: `dist_delay12.tex` (`arXiv:2104.00394v2`),
   Section III, Corollary 1 (line 267) and Section III.A (Eq. (15), lines 271–276):
   > For observable $(P \otimes A, \overline{D}_C)$, the gain matrix $K$ can be designed such that $\rho(\widehat{A}) < 1$.

2. **Note**:
   - For an unconstrained full matrix gain $L$, observability of $(P \otimes A, \overline{D}_C)$ implies detectability of $(P \otimes A, \overline{D}_C (P \otimes A))$ and hence existence of a Schur-stabilizing gain $L$. However, in the distributed estimator Eqs. (6)–(14), $K = \mathrm{blockdiag}(K_1, \dots, K_N)$ is constrained to be block-diagonal across sensors. Under this block-diagonal structural constraint, observability of $(P \otimes A, \overline{D}_C)$ does not suffice to guarantee existence of a Schur-stabilizing block-diagonal gain $K$.
   - Take $N = 2$, $n = 2$, $P = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$, $A = 4 I_2$, and $C = I_2$. Here $P$ is positive, symmetric, row-stochastic, self-damped, and irreducible; $A$ is invertible and self-damped; $(A, C)$ and $(P \otimes A, \overline{D}_C)$ are observable; and neither $(A, C_i)$ is locally observable. Yet for any block-diagonal $K = \mathrm{blockdiag}(K_1, K_2)$, the characteristic polynomial $\lambda^4 + c_3 \lambda^3 + c_2 \lambda^2 + c_1 \lambda + c_0$ of $\widehat{A} = P \otimes A - K \overline{D}_C (P \otimes A)$ satisfies $32(-c_3) - 4(-c_1) + 3 c_0 = 192$, whereas any $4 \times 4$ Schur-stable matrix satisfies $|32(-c_3) - 4(-c_1) + 3 c_0| < 147$.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2104_00394.exists_counterexample_corollary_blockDiag`
     (`Papers/arxiv_2104_00394/Counterexamples.lean`).

4. **Sharp mathematical theorems**:
   - `Papers.arxiv_2104_00394.exists_outputGain_isSchurStable_of_isObservable`,
     `Papers.arxiv_2104_00394.exists_gramGain_isSchurStable_of_isObservable`, and
     `Papers.arxiv_2104_00394.isSchurStable_delayFreeClosedLoopMatrix_iff_stein`
     (`Papers/arxiv_2104_00394/DistributedEstimator.lean`).

---

### 4. Nonnegativity or Uniform-Delay Condition in Appendix Lemma 5

1. **Source location**: `dist_delay12.tex` (`arXiv:2104.00394v2`),
   Appendix, Lemma 5 (lines 539–554):
   > Given matrix $A$ with $\rho(A) < 1$, we have $\rho(\overline{A}) \le \rho(A)^{\frac{1}{\overline{\tau}+1}} < 1$ with $\overline{A}$ as the augmented form of $A$ via Eq. (3).

2. **Note**:
   - The proof in lines 548–551 establishes $\rho(\overline{A}) = \rho(A)^{\frac{1}{r+1}} \le \rho(A)^{\frac{1}{\overline{\tau}+1}} < 1$ when all links share a uniform delay $\tau_{ij} = r \le \overline{\tau}$. While this extends to arbitrary bounded delays $0 \le \tau_{ij} \le \overline{\tau}$ whenever $A \ge 0$ is entrywise nonnegative, it fails for general signed matrices $A$ with heterogeneous delays (including orthogonal contractions and nilpotent matrices $A^2 = 0$).

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2104_00394.exists_not_isSchurStable_delayAugmented_of_signed`
     (`Papers/arxiv_2104_00394/AugmentedMatrix.lean`) and
     `Papers.arxiv_2104_00394.exists_nilpotent_signed_delayAugmented_unstable`
     (`Papers/arxiv_2104_00394/Counterexamples.lean`).

4. **Sharp mathematical theorems**:
   - `Papers.arxiv_2104_00394.spectralRadius_delayAugmented_of_uniform`,
     `Papers.arxiv_2104_00394.isSchurStable_delayAugmented_of_uniform`,
     `Papers.arxiv_2104_00394.perronRoot_delayAugmented_le_of_nonneg`, and
     `Papers.arxiv_2104_00394.isSchurStable_delayAugmented_of_nonneg`
     (`Papers/arxiv_2104_00394/AugmentedMatrix.lean`).

---

### 5. Heterogeneous-Delay Spectral-Radius Bound in Theorem 1 (Eq. (16))

1. **Source location**: `dist_delay12.tex` (`arXiv:2104.00394v2`),
   Section III.B, Theorem 1 (lines 288–299) and Eq. (16) (line 295):
   > $$\rho(\underline{\widehat{A}}) \le \rho(P \otimes A^{\overline{\tau}+1} - K \overline{D}_C (P \otimes A^{\overline{\tau}+1}))^{\frac{1}{\overline{\tau}+1}}$$

2. **Note**:
   - Because the closed-loop blocks $(I_{Nn} - K \overline{D}_C)(P_r \otimes A^{r+1})$ contain negative entries even when $P$ and $A$ are nonnegative, Lemma 5 does not apply in the heterogeneous-delay regime: for both unstable plants ($\rho(A) = 2 > 1$) and Schur-stable plants ($\rho(A) = 1/2 < 1$), nilpotent delay-free and two-step closed-loop matrices ($\rho = 0 < 1$) can still produce $\det(\underline{\widehat{A}}) > 1$ and $\rho(\underline{\widehat{A}}) > 1$ under heterogeneous link delays $\tau_{ij} \in \{0, 1\}$.

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2104_00394.exists_counterexample_thm1_unstable_plant` and
     `Papers.arxiv_2104_00394.exists_counterexample_thm1_schur_plant`
     (`Papers/arxiv_2104_00394/Counterexamples.lean`).

4. **Sharp mathematical theorems**:
   - `Papers.arxiv_2104_00394.spectralRadius_closedLoopDelayMatrix_of_uniform`,
     `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_uniform_iff`,
     `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_sum_linfty_opNorm_lt_one`,
     `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_lyapunov_sum_lt_one`, and
     `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one`
     (`Papers/arxiv_2104_00394/DelayStability.lean` and `Papers/arxiv_2104_00394/CycleWitness.lean`).

## Source & Attribution

- **Title**: *Consensus-Based Distributed Estimation in the Presence of Heterogeneous, Time-Invariant Delays*
- **Author(s)**: Mohammadreza Doostmohammadian, Usman A. Khan, Mohammad Pirani, Themistoklis Charalambous
- **Copyright**: Copyright © 2021 Mohammadreza Doostmohammadian, Usman A. Khan, Mohammad Pirani, Themistoklis Charalambous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00394 (`arXiv:2104.00394v2`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the algebraic, spectral, structural-observability, feedback-stabilization,
delay-stability, and convergence-rate theory of `arXiv:2104.00394v2` (`dist_delay12.tex`) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms:

1. **Global plant observability and neighborhood non-observability (Section II.A, Assumption 1, Remark 1)**:
   We formalize `IsGloballyObservablePlant`, its detectability consequence
   `IsGloballyObservablePlant.isDetectable`, and the aggregated in-neighborhood measurement operator
   `inNeighborhoodSensorSum`, proving both on a minimal `3`-sensor cycle and on the Section IV
   `4`-sensor cycle (`N = 4, n = 6`) that global observability can hold when neither individual
   sensors nor in-neighborhood sensor sums are observable.
2. **Delay-augmented consensus matrices, Kronecker spectra, and companion factorizations (Section II.B–C, Appendix Lemmas 3–5)**:
   Splitting a row-stochastic matrix $P \in \mathbb{R}^{N \times N}$ by bounded link delays
   $0 \le \tau_{ij} \le \overline{\tau}$ ($\tau_{ii} = 0$) yields a row-stochastic block-companion
   matrix $\overline{P}$ with spectral radius $1$, SIA consensus convergence
   $P^k \to \mathbf{1}_N \pi^\top$, exact Kronecker spectrum and spectral-radius factorization
   (Lemma 3), single-block companion characteristic polynomial factorization (Lemma 4), and
   uniform-delay and nonnegative heterogeneous-delay spectral bounds (Lemma 5).
3. **Distributed estimator dynamics, structural observability, and feedback gain design (Section III, Eqs. (5)–(15), Lemma 1, Corollary 1)**:
   We formalize the two-step local estimator recursion and its augmented representation, prove
   unconditional structural observability of $(P \otimes A, \overline{D}_C)$ for strongly connected
   self-damped sensor networks together with unconditional Zariski-dense polynomial genericity
   (Lemma 1 and Section III.D item 2), and prove centralized DARE stabilization and Stein LMI
   characterization for block-diagonal gains (Corollary 1 and Eq. (15)).
4. **Delay-dependent stability, operational `Θ(1 / (1 - ρ))` convergence time, and four-sensor cycle witness (Section III.B–C, Theorem 1, Lemma 2, Section IV)**:
   We prove the uniform-delay spectral identity and heterogeneous-delay small-gain and sensor-level
   Perron-majorant stability criteria (Theorem 1), define the operational matrix $\varepsilon$-convergence
   horizon `matrixConvergenceTime` and prove unconditional $\Omega(1 / (1 - \rho))$ and
   $O(1 / (1 - \rho))$ bounds plus the exact Ghaderi–Srikant asymptotic limit $1 / (-\log \rho)$
   specialized to delayed and delay-free error trajectories (Lemma 2 and Eq. (17)), and verify the
   four-sensor directed-cycle witness on a six-state unstable plant with $\rho(A) = 26 / 25 = 1.04$
   (Section IV).

## Module Overview

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Spectral radius, row norms, consensus, digraph patterns, and DARE preliminaries | `Papers/arxiv_2104_00394/SpectralPrelims.lean` | `realSpectralRadius`, `linftyRowNorm`, `exists_norm_pow_le_of_realSpectralRadius_lt`, `samePattern`, `influenceDigraph`, `structuredMatrices`, `kalmanObsMatrix`, `exists_gain_mul_isSchurStable_of_isObservable` |
| Appendix Lemma 3 | `Papers/arxiv_2104_00394/KroneckerSpectrum.lean` | `mem_spectrum_kronecker`, `spectrum_kronecker_eq`, `spectralRadius_kronecker`, `perronRoot_kronecker` |
| Section II.B–C (Eq. (3), Assumption 2) and Appendix Lemmas 4–5 | `Papers/arxiv_2104_00394/AugmentedMatrix.lean` | `BoundedDelay`, `delaySplitMatrix`, `blockCompanion`, `delayAugmentedMatrix`, `delayAugmentedMatrix_mem_rowStochastic`, `perronRoot_delayAugmented_eq_one`, `tendsto_pow_consensus_of_isIrreducible_selfDamped`, `charpoly_blockCompanion_single`, `spectralRadius_delayAugmented_of_uniform`, `perronRoot_delayAugmented_le_of_nonneg`, `isSchurStable_delayAugmented_of_nonneg` |
| Section III, Eqs. (5)–(15) and Corollary 1 | `Papers/arxiv_2104_00394/DistributedEstimator.lean` | `obsDiagMatrix`, `obsDiagGram`, `gainDiagMatrix`, `modifiedAugmentedMatrix`, `delayFreeClosedLoopMatrix`, `closedLoopDelayMatrix`, `stackWindow_estimator_step`, `augError_step_noiseless`, `delayFreeError_step_noiseless`, `augState_step_noisy`, `exists_outputGain_isSchurStable_of_isObservable`, `exists_gramGain_isSchurStable_of_isObservable`, `isSchurStable_delayFreeClosedLoopMatrix_iff_stein` |
| Spanning-tree perturbation construction for Lemma 1 | `Papers/arxiv_2104_00394/StructuralPerturbation.lean` | `exists_structuredMatrices_isObservable` |
| Assumption 1, Remark 1, Lemma 1, and Section III.D item 2 | `Papers/arxiv_2104_00394/StructuralObservability.lean` | `IsGloballyObservablePlant`, `IsGloballyObservablePlant.isDetectable`, `inNeighborhoodSensorSum`, `exists_globallyObservable_not_inNeighborhood_observable`, `exists_structuredMatrices_rowStochastic_isObservable`, `exists_zariski_dense_observable_weights`, `isStructurallyObservable_kronecker_of_isIrreducible`, `exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible` |
| Section III.B, Theorem 1 (Eq. (16)) companion criteria | `Papers/arxiv_2104_00394/DelayStability.lean` | `delayClosedLoopCompanion`, `delayFreeClosedLoop`, `charpoly_delayClosedLoopCompanion_of_uniform`, `spectralRadius_delayClosedLoopCompanion_of_uniform`, `isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one`, `isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one`, `isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one` |
| Closed-loop bridges and Section IV cycle witness | `Papers/arxiv_2104_00394/CycleWitness.lean` | `isSchurStable_closedLoopDelayMatrix_of_uniform_iff`, `spectralRadius_closedLoopDelayMatrix_of_uniform`, `isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one`, `cycleFourMatrix`, `plantSixMatrix`, `sensorFourMatrix`, `not_isObservable_plantSixMatrix_inNeighborhood`, `isSchurStable_delayFreeClosedLoopMatrix_cycle_witness`, `isSchurStable_closedLoopDelayMatrix_cycle_witness` |
| Non-vacuous counterexamples (Lemma 1, Corollary 1, Theorem 1, Lemma 5) | `Papers/arxiv_2104_00394/Counterexamples.lean` | `exists_counterexample_lem1_unperturbed_consensus`, `exists_counterexample_corollary_blockDiag`, `exists_nilpotent_signed_delayAugmented_unstable`, `exists_counterexample_thm1_unstable_plant`, `exists_counterexample_thm1_schur_plant` |
| Section III.C, Eq. (17) and Lemma 2 | `Papers/arxiv_2104_00394/ConvergenceRate.lean` | `matrixConvergenceTime`, `matrixConvergenceTime_lower_bound`, `matrixConvergenceTime_upper_bound`, `tendsto_matrixConvergenceTime_div_log`, `closedLoopDelayMatrix_uniform_convergenceRate`, `closedLoopDelayMatrix_convergenceTime_theta`, `delayFreeClosedLoopMatrix_convergenceTime_theta` |
