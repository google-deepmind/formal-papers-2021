# Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Aswathylakshmi P** and **Radha Krishna Ganti**, *Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition* (`arXiv:2110.12532v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalization notes below refer to the compiled source `main.tex` (`arXiv:2110.12532v1`).

### 1. Omitted Non-Degeneracy and Dimension Hypotheses in Appendix Lemma 1

- **Location**: Appendix, *Uniqueness of the solution*, Lemma 1 (`main.tex`, lines 937–972, Eqs. (15)–(20)).
- **Source statement**:
  > If $\{\mathbf{\hat{X}, \hat{H}}\}$ and $\{\mathbf{\tilde{X}, \tilde{H}}\}$ are two solutions to (4), then they are related to each other by the scalar transform $\mathbf{\tilde{X}} = (\tfrac{1}{\lambda})\mathbf{\hat{X}}$ and $\mathbf{\tilde{H}} = \lambda\mathbf{\hat{H}}$.
- **Note**: As stated without standing dimension and non-degeneracy hypotheses on $N, L$, the diagonal matrices $\mathbf{\hat{X}}, \mathbf{\tilde{X}} \in \mathbb{C}^{N \times N}$, and the channel matrix $\mathbf{\hat{H}} \in \mathbb{C}^{L \times N_r}$, the scalar-uniqueness conclusion does not hold unconditionally:
  1. **Strict dimension bound $L < N$**: Line 959 expands row $\mathbf{f}_{L+1}$ of $\mathbf{F}_L$ as a linear combination of the first $L$ rows $\mathbf{f}_1, \dots, \mathbf{f}_L$, which requires $L + 1 \le N$ (i.e., $L < N$). When $L = N$, $\mathbf{F}_L = \mathbf{F}_N$ is invertible, so any nonsingular diagonal $\mathbf{X}^*$ yields $\mathbf{H}^* = \mathbf{F}_N^{-1}(\mathbf{X}^*)^{-1}\mathbf{F}_N$ solving $\mathbf{X}^* \mathbf{F}_N \mathbf{H}^* = \mathbf{F}_N$ without $\mathbf{X}^*$ being a scalar multiple of $\mathbf{I}_N$.
  2. **Full row rank $\operatorname{rank}(\mathbf{\hat{H}}) = L$**: Reducing $\mathbf{\hat{X}} \mathbf{F}_L \mathbf{\hat{H}} = \mathbf{\tilde{X}} \mathbf{F}_L \mathbf{\tilde{H}}$ (Eq. (16)) to $\mathbf{X}^* \mathbf{F}_L \mathbf{H}^* = \mathbf{F}_L$ (Eq. (17)) requires $\mathbf{\hat{H}}$ to be right-invertible, i.e., $\operatorname{rank}(\mathbf{\hat{H}}) = L$ (which also entails $L \le N_r$ and $\mathbf{\hat{H}} \ne 0$). When $\mathbf{\hat{H}} = \mathbf{\tilde{H}} = 0$, any pair of nonsingular diagonal matrices $\mathbf{\hat{X}}, \mathbf{\tilde{X}}$ satisfies $\mathbf{\hat{X}} \mathbf{F}_L \mathbf{\hat{H}} = 0 = \mathbf{\tilde{X}} \mathbf{F}_L \mathbf{\tilde{H}}$.
  3. **Nonsingular diagonal factors $\mathbf{\hat{X}}, \mathbf{\tilde{X}}$**: Line 952 assumes $\mathbf{X}^*$ is a rank-$N$ diagonal matrix and inverts it; if $\mathbf{\hat{X}} = 0$ and $\mathbf{\tilde{H}} = 0$ while $\mathbf{\tilde{X}} = \mathbf{I}_N$ and $\operatorname{rank}(\mathbf{\hat{H}}) = L$, then $\mathbf{\hat{X}} \mathbf{F}_L \mathbf{\hat{H}} = 0 = \mathbf{\tilde{X}} \mathbf{F}_L \mathbf{\tilde{H}}$ without $\mathbf{\tilde{X}} = \lambda^{-1} \mathbf{\hat{X}}$.
- **Formalization & Counterexamples**:
  - Amended theorem (`0 < L < N`, non-vanishing diagonal entries of `xHat` and `xTilde`, and `HHat.rank = L`): `Papers.arxiv_2110_12532.appendix_lemma1_uniqueness` in [`Papers/arxiv_2110_12532/UniquenessAndErrata.lean`](Papers/arxiv_2110_12532/UniquenessAndErrata.lean).
  - Compiling counterexamples on genuine matrices for each omitted hypothesis in [`Papers/arxiv_2110_12532/UniquenessAndErrata.lean`](Papers/arxiv_2110_12532/UniquenessAndErrata.lean):
    - `Papers.arxiv_2110_12532.counterexample_appendix_lemma1_eq_dim` (`N = 2, L = 2, N_r = 2`, failing `L < N`).
    - `Papers.arxiv_2110_12532.counterexample_appendix_lemma1_zero_channel` (`N = 2, L = 1, N_r = 1`, failing `HHat.rank = L`).
    - `Papers.arxiv_2110_12532.counterexample_appendix_lemma1_zero_data` (`N = 2, L = 1, N_r = 1`, failing invertibility of `xHat`).

### 2. Dimension Subscript in Appendix Proof Note

- **Location**: Appendix, proof of Lemma 1 (`main.tex`, line 971).
- **Note**: Line 971 writes $\mathbf{H}^* = \lambda \mathbf{I}_{N_r}$ while applying Eq. (17) ($\mathbf{X}^* \mathbf{A} \mathbf{H}^* = \mathbf{A}$ with $\mathbf{A} = \mathbf{F}_L \mathbf{\hat{H}} \in \mathbb{C}^{N \times N_r}$), where left-multiplication $\mathbf{\tilde{H}} = \mathbf{H}^* \mathbf{\hat{H}}$ (line 948) uses $\mathbf{H}^* = \lambda \mathbf{I}_L$ (as in Eq. (20), line 967) and right-multiplication $\mathbf{\tilde{H}} = \mathbf{\hat{H}} (\lambda \mathbf{I}_{N_r})$ produces the same scaled matrix $\lambda \mathbf{\hat{H}}$.

## Source & Attribution

- **Title**: *Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition*
- **Author(s)**: Aswathylakshmi P, Radha Krishna Ganti
- **Copyright**: Copyright © 2021 Aswathylakshmi P, Radha Krishna Ganti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12532 (`arXiv:2110.12532v1`); DOI: https://doi.org/10.1109/WCNC51071.2022.9771783; Proceedings of the 2022 IEEE Wireless Communications and Networking Conference (WCNC), 2524-2529
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All analytical system models, optimization updates, compression-ratio identities and asymptotics, complexity operation counts, and uniqueness results in `arXiv:2110.12532v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2110_12532`:

- **Section II & Section III.A (OFDM Circular Convolution, Truncated DFT, and Frobenius Least Squares)**: Time-domain circular convolution `y_r[n] = (x ⊛ h_r)[n]`, the unnormalized `N × N` DFT matrix `F_N` (bridged to unitary `Matrix.dftMatrix N`), Vandermonde invertibility of every `L × L` row submatrix of the truncated DFT `F_L` (`rank(F_L) = L` for `L ≤ N`), frequency-domain diagonalization `F_N Y_sig = diag(F_N x) F_L H_t` (Eqs. (1)–(2)), and left/right global Frobenius least-squares optimality of the Moore–Penrose pseudoinverse.
- **Section III.A & Recovery at BBU (SU-MIMO Alternating Minimization, Algorithm 1, Eqs. (4), (9))**: First-column initialization, closed-form pseudoinverse channel update `Ĥ_{k+1} = (X̂_k F_L)† Y_f`, closed-form subcarrier-wise diagonal update `x_{k+1}(m)`, global optimality of each alternating step, monotonic non-increase of `‖Y_f - X̂_k F_L Ĥ_k‖_F^2`, reciprocal scalar invariance `(λ⁻¹ X̂) F_L (λ Ĥ) = X̂ F_L Ĥ`, and noiseless maximal ratio combining (MRC) symbol recovery at the BBU.
- **Section II & Section III.B (MU-MIMO Alternating Minimization, Algorithm 2, Eqs. (5)–(8), (10))**: Multi-user circular-convolution received matrix, block-diagonal factorization `F_N Y_sig = [X_f(1) ⋯ X_f(N_u)] diag(F_L) [H_t(1)^T ⋯ H_t(N_u)^T]^T`, alternating updates `Ĥ_{k+1} = (X̂_k diag(F_L))† Y_f` and `x_{k+1}^T(m) = y_m^T B_m†` (including the full-row-rank formula `B_mᴴ (B_m B_mᴴ)⁻¹`), step-wise optimality and objective monotonicity, user-wise scalar invariance, and noiseless zero-forcing (ZF) equalization at the BBU.
- **Section III & Section IV.A, IV.C (Compression Ratios and Algorithm Complexity, Eqs. (3), (8), (11)–(14), Tables I–II)**: Exact SU-MIMO and MU-MIMO compression ratios `CR_{SU}`, `CR_{MU}` vs. PCA baselines `CR_{SU,PCA}`, `CR_{MU,PCA}`, strict superiority for `L > 1`, asymptotic limit `CR / CR_{PCA} → L` as `N → ∞`, rational evaluations matching Tables I–II and Fig. 2(b), Gram-inverse expansion `(X̂_k F_L)† Y_f = (F_L^H X̂_k^H X̂_k F_L)⁻¹ F_L^H X̂_k^H Y_f`, and exact per-iteration multiplication counts bounded by `4 L N N_r` (`O(L N N_r)`).
- **Appendix (Uniqueness of the Solution, Lemma 1, Eqs. (15)–(20))**: Vandermonde row-expansion non-vanishing coefficients, diagonal eigenvalue rigidity, repaired uniqueness up to reciprocal scalar scaling `X̃ = λ⁻¹ X̂` and `H̃ = λ Ĥ` under `0 < L < N`, nonsingular diagonal `X̂, X̃`, and `rank(Ĥ) = L`, together with three compiling counterexamples for the omitted hypotheses (documented in `## Formalization Notes`).
- **Empirical Simulation Boundary**: Section IV.B (Table III and Figs. 2–3) reports Monte Carlo symbol error rate (SER) curves for 64-QAM over TDLA30 channels with exponential antenna correlation; these empirical plots are outside the scope of deductive formalization.

## Module Map

- [`Papers/arxiv_2110_12532.lean`](Papers/arxiv_2110_12532/) — Umbrella module exporting all five submodules.
- [`Papers/arxiv_2110_12532/DFTSystemModel.lean`](Papers/arxiv_2110_12532/DFTSystemModel.lean) — DFT roots of unity, `dftMatrixRaw`, `truncatedDFT`, Vandermonde submatrix invertibility, circular convolution, Eq. (1)–(2) diagonalization, and left/right Frobenius least-squares optimality.
- [`Papers/arxiv_2110_12532/SUMIMOAlternatingMin.lean`](Papers/arxiv_2110_12532/SUMIMOAlternatingMin.lean) — Algorithm 1 updates, step-wise global optimality, objective monotonicity, scalar invariance, and BBU MRC recovery.
- [`Papers/arxiv_2110_12532/MUMIMOAlternatingMin.lean`](Papers/arxiv_2110_12532/MUMIMOAlternatingMin.lean) — Multi-user block-diagonal factorization (Eqs. (5)–(6)), Algorithm 2 updates, step-wise global optimality, objective monotonicity, user-wise scalar invariance, and BBU ZF recovery.
- [`Papers/arxiv_2110_12532/CompressionAndComplexity.lean`](Papers/arxiv_2110_12532/CompressionAndComplexity.lean) — Compression ratios (Eqs. (3), (8), (11)–(13)), large-`N` asymptotics, Tables I–II checks, Gram-inverse identity (Eq. (14)), and `O(L N N_r)` operation counts.
- [`Papers/arxiv_2110_12532/UniquenessAndErrata.lean`](Papers/arxiv_2110_12532/UniquenessAndErrata.lean) — Appendix Lemma 1 uniqueness theorem and counterexamples for the omitted dimension/rank hypotheses.
- `## Formalization Notes` — Formalization notes and statement discrepancies for Appendix Lemma 1.
