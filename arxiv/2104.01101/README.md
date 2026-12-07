# Fast and Accurate Randomized Algorithms for Low-Rank Tensor Decompositions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linjian Ma and Edgar Solomonik, *"Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions"* (`arXiv:2104.01101v2`, submitted April 2, 2021), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note documents a mathematical discrepancy in the sample-complexity statements for Kronecker leverage-score sampling in Linjian Ma and Edgar Solomonik, *"Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions"* (`arXiv:2104.01101v2`), together with the formal counterexamples (`Papers/arxiv_2104_01101/Errata.lean`) and adjusted formulations (`Papers/arxiv_2104_01101/LeverageSamplingLS.lean`).

### 1. Omitted Logarithmic Coupon-Collector Factor in Leverage-Score Sampling Bounds

- **Compiled locations in `arXiv:2104.01101v2`**:
  - **Lemma A.10** (`contents/leverage.tex:36-39`, ``): states that $m = \mathcal{O}(R^{N-1} / (\varepsilon^2 \delta))$ leverage-score row samples suffice for $\mathbf{S} \in \mathbb{R}^{m \times s^{N-1}}$ to be a $(1/2, \delta, \varepsilon)$-accurate sketching matrix for $\mathbf{P} = \mathbf{A}^{(1)} \otimes \cdots \otimes \mathbf{A}^{(N-1)} \in \mathbb{R}^{s^{N-1} \times R^{N-1}}$ (with $s > R$).
  - **Theorem A.11** (`contents/leverage.tex:50-64`, ``, eq. ``): states that $m = \mathcal{O}(R^{N-1} / (\varepsilon \delta))$ leverage-score row samples suffice for sketched unconstrained linear least squares with probability at least $1 - \delta$.
  - **Theorem 4.2** (`contents/ls.tex:29-41`, ``): states that $m = \mathcal{O}(R^{N-1} / (\varepsilon^2 \delta))$ leverage-score row samples suffice for sketched rank-$R$ constrained linear least squares with probability at least $1 - \delta$.

- **Mathematical issue**:
  In the proof of Lemma A.10 (`contents/leverage.tex:40-48`), the authors combine the subspace-embedding sample complexity $m = \mathcal{O}(R^{N-1} \log(R^{N-1} / \delta))$ from Lemma A.9 (``) with the approximate matrix multiplication sample complexity $m = \mathcal{O}(R^{N-1} / (\varepsilon^2 \delta))$ from Lemma A.8 (``), and simplify the sum to $\mathcal{O}(R^{N-1} / (\varepsilon^2 \delta))$, dropping the $\log(R^{N-1})$ factor.

  At fixed accuracy $\varepsilon = 1/2$ and failure probability $\delta = 1/2$, any linear bound $m \le C R^{N-1}$ fails for sufficiently large $R$: when $\mathbf{P} = \mathbf{A}^{(1)} \otimes \mathbf{A}^{(2)} \in \mathbb{R}^{(R+1)^2 \times R^2}$ ($N = 3$, $s = R + 1 > R \ge 2$) is formed from tall orthonormal-column factors $\mathbf{A}^{(k)}$ embedding $\mathbb{R}^R$ into the first $R$ coordinates of $\mathbb{R}^{R+1}$, the leverage-score distribution is uniform over $R^2$ active basis rows. By the coupon-collector bound, drawing $m \le C R^2$ rows misses at least one active row with probability greater than $1/2$ for large $R$, causing $\mathbf{S}\mathbf{P}$ to lose rank (violating the $1/2$-subspace embedding property and allowing minimum-norm sketched least-squares solutions to incur arbitrarily large true residual).

- **Formal counterexamples (`Papers/arxiv_2104_01101/Errata.lean`)**:
  - `Papers.arxiv_2104_01101.probReal_all_errataActiveRows_sampled_le`: proves via the Cantelli second-moment inequality that for any $R \ge 2$ and sample size $m$, the probability under `Matrix.leverageScoreProductMeasure` of sampling all $R^2$ active rows of `errataKronP R` is at most $1 / (1 + R^2 (1 - 1 / R^2)^m)$.
  - `Papers.arxiv_2104_01101.errata_not_isAccurateSketchingMatrix_without_log`: proves that for every $C > 0$, there exists $R \ge 2$ ($s = R + 1 > R$) with $1 \le C (R^2 / (\varepsilon^2 \delta))$ at $\varepsilon = \delta = 1/2$ such that for all $m \in \mathbb{N}$ satisfying $m \le C (R^2 / (\varepsilon^2 \delta))$, `leverageSamplingMatrix (errataKronP R)` is not $(1/2, \delta, \varepsilon)$-accurate.
  - `Papers.arxiv_2104_01101.errata_leverage_unconstrained_ls_fails_without_log`: proves that for every $C > 0$ and $C' \ge 0$, there exist $R \ge 2$ ($s = R + 1 > R$) and a right-hand side $\mathbf{B}$ with strictly positive optimal residual $0 < \|\mathbf{P}\mathbf{X}_{\mathrm{opt}} - \mathbf{B}\|_F$ and $1 \le C (R^2 / (\varepsilon \delta))$ at $\varepsilon = \delta = 1/2$ such that for all $m \in \mathbb{N}$ satisfying $m \le C (R^2 / (\varepsilon \delta))$, the canonical minimum-norm sketched solution $\tilde{\mathbf{X}}_{\mathrm{opt}} = (\mathbf{S}\mathbf{P})^+ (\mathbf{S}\mathbf{B})$ satisfies $\|\mathbf{P}\tilde{\mathbf{X}}_{\mathrm{opt}} - \mathbf{B}\|_F^2 \le (1 + C'\varepsilon) \|\mathbf{P}\mathbf{X}_{\mathrm{opt}} - \mathbf{B}\|_F^2$ with probability strictly less than $1 - \delta = 1/2$.
  - `Papers.arxiv_2104_01101.errata_leverage_rank_constrained_ls_fails_without_log`: proves the analogous failure for rank-$R$ constrained least squares: for every $C > 0$ and $C' \ge 0$, there exist $R \ge 2$ ($s = R + 1 > R$) and $\mathbf{B}$ with exact rank-$R$ optimum $\mathbf{X}_R$ ($0 < \|\mathbf{P}\mathbf{X}_R - \mathbf{B}\|_F$) and $1 \le C (R^2 / (\varepsilon^2 \delta))$ at $\varepsilon = \delta = 1/2$ such that for all $m \in \mathbb{N}$ satisfying $m \le C (R^2 / (\varepsilon^2 \delta))$, the sketched rank-$R$ estimator $\tilde{\mathbf{X}}_R = ((\mathbf{S}\mathbf{P})^+ (\mathbf{S}\mathbf{B}))_R$ satisfies $\|\mathbf{P}\tilde{\mathbf{X}}_R - \mathbf{B}\|_F^2 \le (1 + C'\varepsilon) \|\mathbf{P}\mathbf{X}_R - \mathbf{B}\|_F^2$ with probability strictly less than $1 - \delta = 1/2$.

- **Adjusted formulation (`Papers/arxiv_2104_01101/LeverageSamplingLS.lean`)**:
  Retaining the additive logarithmic subspace-embedding term $12 R^{N-1} \log(4 R^{N-1} / \delta)$ from Lemma A.9 yields the true sufficient sample complexities:
  - `Papers.arxiv_2104_01101.isAccurateSketchingMatrix_leverageSampling`: $(1/2, \delta, \varepsilon)$-accuracy holds whenever $12 R^{N-1} \log(4 R^{N-1} / \delta) + 2 R^{N-1} / (\varepsilon^2 \delta) \le m$.
  - `Papers.arxiv_2104_01101.leverageSampling_unconstrained_ls`: $(1 + 4\varepsilon)$ unconstrained least-squares accuracy holds with probability at least $1 - \delta$ whenever $12 R^{N-1} \log(4 R^{N-1} / \delta) + 2 R^{N-1} / (\varepsilon \delta) \le m$.
  - `Papers.arxiv_2104_01101.leverageSampling_rank_constrained_ls`: $(1 + 24\varepsilon)$ rank-$R$ constrained least-squares accuracy holds with probability at least $1 - \delta$ whenever $12 R^{N-1} \log(4 R^{N-1} / \delta) + 2 R^{N-1} / (\varepsilon^2 \delta) \le m$.

## Source & Attribution

- **Title**: *Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
- **Author(s)**: Linjian Ma, Edgar Solomonik
- **Copyright**: Copyright © 2021 Linjian Ma, Edgar Solomonik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01101 (`arXiv:2104.01101v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Mathematical scope**: All compiled definitions, algorithms, lemmas, theorems, structural identities, and analytical examples in `arXiv:2104.01101v2` (Sections 2–6 and Appendices A–B) are formalized, including:
  - Tucker decomposition, HOOI subproblem equivalence, CP decomposition, CP-via-Tucker exactness, and randomized ALS algorithms (`Tucker-ALS`, `CP-ALS`, `Init-RRF`, `Sketch-Tucker-ALS`, `RSVD-LRLS`, `CP-Sketch-Tucker`).
  - Kronecker-product leverage-score factorization, importance sampling, matrix/tensor coherence, and `(γ, δ, ε)`-accurate sketching matrices.
  - Unconstrained, rank-constrained, and general linearly constrained sketched least squares via `(1/2, δ, ε)`-accurate sketching matrices, `TensorSketch`, and leverage-score sampling.
  - Composite CountSketch + Gaussian sketching (`Init-RRF`), Gaussian-Wishart inverse-trace expectation, `0.99`-probability low-rank subspace approximation, and high-coherence sparse-spike initialization sensitivity for leverage-score sampling.
  - Rigorous Kronecker counterexamples and adjusted formulations for the omitted logarithmic coupon-collector factor in the leverage-score sampling complexity bounds (documented in `## Formalization Notes`).
- **Empirical sections**: Section 7 (`sec:exp`, empirical fitness boxplots and runtime sweeps) and the Section 6 (`sec:cost`) asymptotic computational operation counts contain experimental benchmarks and complexity-table prose rather than mathematical theorems and are outside the formalization scope (Algorithms 4–6 defined in Section 6 are formalized in `Defs.lean`).

## Module Map

- `PaperLib/NumericalAnalysis/LinearAlgebra/TensorSketch.lean`: paper-independent 3-wise uniform CountSketch and order-`d` TensorSketch cyclic-convolution identities, 4-wise Rademacher Wick moment formulas (`Matrix.IsFourWiseRademacherSign.integral_mul_four`), CountSketch second-moment norm preservation (`Matrix.integral_frobenius_norm_sq_countSketch_mul`, `𝔼[‖Φ A‖_F^2] = ‖A‖_F^2`), second-moment approximate matrix multiplication (`2/m` for CountSketch and `(2 + 3^d)/m` for order-`d` TensorSketch), and CountSketch `(1 ± γ)` oblivious subspace-embedding concentration bounds (`Matrix.measureReal_countSketch_subspaceEmbedding_orthonormal`).
- `Papers/arxiv_2104_01101/Defs.lean`: Kronecker chain matrices (`kronChainMatrix`), Tucker/HOOI objectives (`tuckerObjective`, `compModeKronOp`, `ttmcExcept`, `hooi_subproblem_eq`), CP-via-Tucker exactness (`cpEval`, `hosvd_exact_of_cpEval`), randomized ALS algorithms (`rsvdLRLS`, `initRRF`, `sketchTuckerALS`, `cpSketchTucker`), and orthogonal column-space projectors (`colSpaceProjector`).
- `Papers/arxiv_2104_01101/SketchingDefs.lean`: column-space leverage scores (`colSpaceLeverageScore`), leverage-score sampling probabilities and matrices (`leverageSamplingProb`, `leverageSamplingMatrix`), matrix and tensor coherence (`matrixCoherence`, `tensorModeCoherence`), and `(γ, δ, ε)`-accurate sketching matrices (`IsAccurateSketchingMatrix`).
- `Papers/arxiv_2104_01101/RankConstrainedLS.lean`: best rank-`≤ r` Frobenius approximation (`IsBestRankApprox`), unconstrained sketched least squares (`unconstrained_ls_of_accurateSketch`), Mirsky singular-value perturbation (`mirsky_singularValue_perturbation`), and rank-constrained least squares (`rank_constrained_ls_of_accurateSketch`, `rank_constrained_ls_truncatedSVD_of_accurateSketch`).
- `Papers/arxiv_2104_01101/Errata.lean`: genuine Kronecker-product counterexamples (`errata_not_isAccurateSketchingMatrix_without_log`, `errata_leverage_unconstrained_ls_fails_without_log`, `errata_leverage_rank_constrained_ls_fails_without_log`) establishing the necessity of the `log(R^{N-1})` coupon-collector factor.
- `Papers/arxiv_2104_01101/LeverageSamplingLS.lean`: Kronecker leverage-score factorization (`colSpaceLeverageScore_kronChainMatrix`), approximate matrix multiplication (`leverageSampling_approx_matmul`), matrix Chernoff singular-value concentration (`leverageSampling_singularValue_bounds`), and repaired `(1/2, δ, ε)`-accurate sketching and least-squares theorems (`isAccurateSketchingMatrix_leverageSampling`, `leverageSampling_unconstrained_ls`, `leverageSampling_rank_constrained_ls`).
- `Papers/arxiv_2104_01101/TensorSketchLS.lean`: Kronecker–DFT–TensorSketch contraction (`flatTensorSketchMatrix_mul_kronChainMatrix`, `flatTensorSketchMatrix_mul_kronChainMatrix_eq_fft`), TensorSketch approximate matrix multiplication and singular-value bounds (`tensorSketch_approx_matmul`, `tensorSketch_singularValue_bounds`), and unconstrained, rank-constrained, and general linearly constrained least-squares theorems (`tensorSketch_unconstrained_ls`, `tensorSketch_rank_constrained_ls`, `tensorSketch_general_constrained_ls`).
- `Papers/arxiv_2104_01101/GaussianWishartBound.lean`: trace-Frobenius identities and Gaussian-Wishart inverse-trace expectation bound (`gaussian_wishart_projection_lintegral_le`, `∫⁻ ω, ENNReal.ofReal (‖M (I - Q Qᵀ) G (Qᵀ G)ᵀ ((Qᵀ G) (Qᵀ G)ᵀ)⁻¹‖_F^2) ≤ ENNReal.ofReal (‖M‖_F^2 * (R / (k₁ - R - 1)))`).
- `Papers/arxiv_2104_01101/RandomizedRangeInit.lean`: composite CountSketch + Gaussian sketching (`compositeSketchMatrix`, `IsCompositeSketchingEnsemble`, `exists_compositeSketchingEnsemble`) and the `0.99`-probability low-rank subspace approximation theorem (`compositeSketch_good_lowrank_subspace`, `initRRF_good_lowrank_subspace`).
- `Papers/arxiv_2104_01101/SparseSpikeSensitivity.lean`: sparse-spike high-coherence tensor (`sparseSpikePerturbation`, `tensorModeCoherence_sparseSpikePerturbation`) and high-probability spike-blindness and `‖D‖_F^2` residual lower bounds under `m = R` leverage-score sampling (`leverageSampling_misses_sparseSpike`, `sparseSpike_forall_residual_sq_ge`).

## Source Correspondence

| Source Item (`arXiv:2104.01101v2`) | Lean 4 Declaration(s) (`Papers.arxiv_2104_01101.*`) |
| --- | --- |
| Algorithm 1 (``) | `hooiSweepStep`, `tuckerALS` (`Defs.lean`) |
| Algorithm 2 (``) | `cpALSUpdate`, `cpALS` (`Defs.lean`) |
| Section 2 HOOI subproblem equivalence | `tuckerObjective_eq_hooiModeObjective`, `hooi_subproblem_eq` (`Defs.lean`) |
| Section 2 CP-via-Tucker exactness | `multilinearContract_cpFactors`, `hosvd_exact_of_cpEval` (`Defs.lean`) |
| Definition 1 (``) | `Matrix.countSketchOp` (`PaperLib/.../TensorSketch.lean`) |
| Definition 2 (eqs. ``–``) | `Matrix.tensorSketchMatrix` (`PaperLib/.../TensorSketch.lean`), `flatTensorSketchMatrix` (`TensorSketchLS.lean`) |
| Definition 3 (``) | `colSpaceLeverageScore` (`SketchingDefs.lean`) |
| Definition 4 (``) | `leverageSamplingProb`, `leverageSamplingMatrix` (`SketchingDefs.lean`) |
| Lemma 3.1 (``) | `colSpaceLeverageScore_kronChainMatrix`, `leverageSamplingProb_kronChainMatrix` (`LeverageSamplingLS.lean`) |
| Theorem 4.1 (``) | `tensorSketch_rank_constrained_ls` (`TensorSketchLS.lean`) |
| Theorem 4.2 (``) | `leverageSampling_rank_constrained_ls`, `leverageSampling_rank_constrained_ls_truncatedSVD` (`LeverageSamplingLS.lean`); `errata_leverage_rank_constrained_ls_fails_without_log` (`Errata.lean`) |
| Algorithm 3 (``) | `initRRF`, `initRRF_good_lowrank_subspace` (`Defs.lean`, `RandomizedRangeInit.lean`) |
| Section 5 sparse-spike coherence example | `tensorModeCoherence_sparseSpikePerturbation`, `leverageSampling_misses_sparseSpike`, `sparseSpike_forall_residual_sq_ge` (`SparseSpikeSensitivity.lean`) |
| Definition 5 (``) | `compositeSketchMatrix`, `IsCompositeSketchingEnsemble`, `exists_compositeSketchingEnsemble` (`RandomizedRangeInit.lean`) |
| Theorem 5.1 (``) | `compositeSketch_good_lowrank_subspace`, `initRRF_good_lowrank_subspace` (`RandomizedRangeInit.lean`) |
| Algorithm 4 (``) | `sketchTuckerALS` (`Defs.lean`) |
| Algorithm 5 (``) | `rsvdLRLS` (`Defs.lean`) |
| Algorithm 6 (``) | `cpSketchTuckerFactors`, `cpSketchTucker` (`Defs.lean`) |
| Definition 6 (``) | `IsAccurateSketchingMatrix` (`SketchingDefs.lean`) |
| Lemma A.1 (``) | `unconstrained_ls_of_accurateSketch`, `unconstrained_ls_residual_of_accurateSketch` (`RankConstrainedLS.lean`) |
| Lemma A.2 (``) | `mirsky_singularValue_perturbation` (`RankConstrainedLS.lean`) |
| Theorem A.3 (``) | `rank_constrained_ls_deterministic_bound`, `rank_constrained_ls_of_accurateSketch`, `rank_constrained_ls_truncatedSVD_of_accurateSketch` (`RankConstrainedLS.lean`) |
| Lemma A.4 (``) | `tensorSketch_approx_matmul` (`TensorSketchLS.lean`) |
| Lemma A.5 (``) | `tensorSketch_singularValue_bounds` (`TensorSketchLS.lean`) |
| Lemma A.6 (``) | `isAccurateSketchingMatrix_tensorSketch` (`TensorSketchLS.lean`) |
| Theorem A.7 (``) | `tensorSketch_unconstrained_ls` (`TensorSketchLS.lean`) |
| Lemma A.8 (``) | `leverageSampling_second_moment_amm`, `leverageSampling_approx_matmul` (`LeverageSamplingLS.lean`) |
| Lemma A.9 (``) | `leverageSampling_singularValue_bounds` (`LeverageSamplingLS.lean`) |
| Lemma A.10 (``) | `isAccurateSketchingMatrix_leverageSampling` (`LeverageSamplingLS.lean`); `errata_not_isAccurateSketchingMatrix_without_log` (`Errata.lean`) |
| Theorem A.11 (``) | `leverageSampling_unconstrained_ls` (`LeverageSamplingLS.lean`); `errata_leverage_unconstrained_ls_fails_without_log` (`Errata.lean`) |
| Theorem B.1 (``) | `tensorSketch_general_constrained_ls` (`TensorSketchLS.lean`) |
