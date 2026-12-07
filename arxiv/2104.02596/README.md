# Accelerated Gradient Tracking over Time-varying Graphs for Decentralized Optimization

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the decentralized optimization theory in Huan Li and Zhouchen Lin, *"Accelerated Gradient Tracking over Time-varying Graphs for Decentralized Optimization"* (`arXiv:2104.02596v5`; published in JMLR 25(274):1-52, 2024).

## Formalization Notes

Source inspected: `arxiv.tex` (`arXiv:2104.02596v5`, JMLR 2024). Both items below are formal statement discrepancies identified while translating the source text into Lean 4 under standard Lean axioms. Each item includes a machine-checked counterexample satisfying all standing hypotheses of the paper together with a proved repair.

### 1. Smallest Nonzero Laplacian Eigenvalue Identity in Chebyshev Acceleration (Section 2.4.1, Corollaries 1–2, line 506)

- **Source statement (`arXiv:2104.02596v5`, Section 2.4.1, line 506; Corollaries 1–2)**: For a symmetric weight matrix $W$ with graph Laplacian $A = I - W$ having ordered eigenvalues $2 \ge \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{m-1} > \lambda_m = 0$ and second largest singular value $\sigma = \lVert W - \frac{1}{m} \mathbf{1}\mathbf{1}^T \rVert_2$, the text states $\lambda_{m-1} = 1 - \sigma$.
- **Note**: For any eigenvector $v$ of $A = I - W$ orthogonal to $\mathbf{1}$ with eigenvalue $\mu$, the corresponding eigenvalue of $W - \frac{1}{m}\mathbf{1}\mathbf{1}^T$ is $1 - \mu$, so $|1 - \mu| \le \sigma$ holds universally and implies $1 - \sigma \le \lambda_{m-1} \le \lambda_1 \le 1 + \sigma$. However, $\sigma = \max_{\mu \neq 0} |1 - \mu|$ can be attained by the *most negative* eigenvalue of $W$ (largest $\lambda_1 - 1$) rather than the second-largest eigenvalue $1 - \lambda_{m-1}$. In that case $1 - \sigma < \lambda_{m-1}$.
- **Machine-checked counterexample** ([Chebyshev.lean](Papers/arxiv_2104_02596/Chebyshev.lean)): `Papers.arxiv_2104_02596.erratum_chebyshev_min_nonzero_eig_counterexample` constructs $W = \frac{1}{10} I_4 + \frac{9}{20} A_{C_4}$ (`erratumCounterexampleW`) on the 4-cycle graph `cycleGraph4`. We verify `cycleGraph4.Connected`, `W.IsSymm`, `W ∈ doublyStochastic ℝ (Fin 4)`, `IsDecentralizedMatrix cycleGraph4 W`, $\sigma = 4/5$ (from the eigenvalue $-4/5$ of $W$ on $(1,-1,1,-1)$), and $\lambda_3(I - W) = 9/10 \neq 1/5 = 1 - \sigma$.
- **Verified repair** ([Chebyshev.lean](Papers/arxiv_2104_02596/Chebyshev.lean)):
  - `one_sub_sigma_le_minNonzeroLaplacianEigenvalue` proves the universal lower bound $1 - \sigma \le \lambda_{m-1}(I - W)$ for every symmetric doubly stochastic decentralized matrix on a connected graph with $m \ge 2$.
  - `minNonzeroLaplacianEigenvalue_eq_one_sub_sigma_of_posSemidef` proves exact equality $\lambda_{m-1}(I - W) = 1 - \sigma$ under the additional hypothesis `W.PosSemidef`.
  - `graphLaplacian_eigenvalue_mem_Icc_of_ne_zero` verifies that every nonzero eigenvalue of $I - W$ belongs to $[1 - \sigma, \lambda_1]$, so the shifted Chebyshev polynomial contraction `l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le`, the bound $\sigma' \le 0.65$, and the inner step bound `chebyshevStepCount_le_ceil_sqrt_two_div` ($t \le \lceil\sqrt{2/(1-\sigma)}\rceil$) hold without any positive-semidefiniteness hypothesis, preserving the exact gradient and communication complexities of Corollaries 1 and 2 (`chebyshevStaticAccGT_nonstrong_convergence` and `chebyshevStaticAccGT_strong_convergence`).

### 2. Multiple Consensus Subroutine Inner Round Count (Section 2.4.2, Corollaries 3–4, lines 531–534)

- **Source statement (`arXiv:2104.02596v5`, Section 2.4.2, lines 531–534; Corollaries 3–4)**: For a $\gamma$-connected time-varying weight sequence satisfying Assumption 3 with $\gamma$-step spectral contraction factor $\sigma_\gamma < 1$, Section 2.4.2 sets $\zeta = \lceil \gamma / (1 - \sigma_\gamma) \rceil$ and claims that the $\zeta$-step product $W^{k,\zeta}$ satisfies
  $$\lVert \Pi W^{k,\zeta} \mathbf{x} \rVert \le \sigma_\gamma^{\frac{1}{1-\sigma_\gamma}} \lVert \Pi \mathbf{x} \rVert \le \frac{1}{e} \lVert \Pi \mathbf{x} \rVert.$$
- **Note**: Assumption 3 only guarantees consensus contraction $\sigma_\gamma$ across complete $\gamma$-step windows (equation `(9)`), whereas shorter blocks of fewer than $\gamma$ steps are only guaranteed to be nonexpansive (equation `(10)`). Consequently, a window of length $\zeta$ yields $\lfloor \zeta / \gamma \rfloor$ disjoint $\gamma$-blocks, and $\lfloor \lceil \gamma / (1 - \sigma_\gamma) \rceil / \gamma \rfloor$ can be strictly smaller than $1 / (1 - \sigma_\gamma)$, yielding a contraction strictly larger than $1/e$.
- **Machine-checked counterexample** ([MultipleConsensus.lean](Papers/arxiv_2104_02596/MultipleConsensus.lean)): `Papers.arxiv_2104_02596.erratum_mc_window_counterexample` exhibits a 2-agent periodic sequence `(erratumMcGraph, erratumMcW)` with $\gamma = 3$ and $\sigma_3 = 2/5$ (each step applies $I_2$ except $k \equiv 2 \pmod 3$, which uses weights $(7/10, 3/10)$). It satisfies `IsGammaConnected erratumMcGraph 3` and `IsTimeVaryingWeightSeq erratumMcGraph erratumMcW 3 (2 / 5)`. However, the paper's round count $\zeta_{\text{paper}} = \lceil 3 / (1 - 2/5) \rceil = 5$ contains only $\lfloor 5/3 \rfloor = 1$ complete 3-block, so on $x_0 = (1, -1)$ it gives $\lVert \Pi u^5 \rVert = \frac{2}{5} \lVert \Pi x_0 \rVert > e^{-1} \lVert \Pi x_0 \rVert$.
- **Verified repair** ([MultipleConsensus.lean](Papers/arxiv_2104_02596/MultipleConsensus.lean)):
  - Defining `mcRepairedRounds γ σ_γ = γ * Nat.ceil (1 / (1 - σ_γ))` ensures $\lceil 1 / (1 - \sigma_\gamma) \rceil$ complete disjoint $\gamma$-blocks per virtual step.
  - `l2OpNorm_mcVirtualWeight_sub_completeConsensus_le` and `norm_consensusProj_mcSubroutineSeq_le` prove $\lVert W^{k,\zeta} - \frac{1}{m}\mathbf{1}\mathbf{1}^T \rVert_2 \le e^{-1}$ and $\lVert \Pi u^\zeta \rVert \le e^{-1}\lVert \Pi x_0 \rVert$.
  - `mcRepairedRounds_le` proves $\zeta \le 2\gamma / (1 - \sigma_\gamma) = \mathcal{O}(\gamma / (1 - \sigma_\gamma))$ (for the counterexample parameters, `mcRepairedRounds 3 (2/5) = 6`), preserving all asymptotic communication complexity rates in Corollaries 3 and 4 (`mcTimeVaryingAccGT_nonstrong_convergence` and `mcTimeVaryingAccGT_strong_convergence`).

## Source & Attribution

- **Title**: *Accelerated Gradient Tracking over Time-varying Graphs for Decentralized Optimization*
- **Author(s)**: Huan Li, Zhouchen Lin
- **Copyright**: Copyright © 2021 Huan Li, Zhouchen Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02596 (`arXiv:2104.02596v5`); Journal of Machine Learning Research (JMLR), 25(274):1-52, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, algorithms, intermediate lemmas (Lemmas 1–11), main convergence theorems (Theorems 1–4), corollaries (Corollaries 1–4), remarks (including Remarks 2, 3, and 5), Chebyshev acceleration, multiple consensus subroutine, and complete proofs in `arxiv.tex` (`arXiv:2104.02596v5`, JMLR 2024) are formalized in Lean 4 inside `namespace Papers.arxiv_2104_02596` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Verified source repairs**: Two statement discrepancies identified during formalization (the Laplacian eigenvalue identity in Section 2.4.1, line 506, and the multiple-consensus window length in Section 2.4.2, lines 531–534) are documented in `## Formalization Notes`, accompanied by machine-checked counterexamples satisfying all standing assumptions and formally proved amended bounds.
- **Outside theorem scope**: Informal literature-comparison tables (Tables 1 and 2) and open-problem discussions (such as Remark 8 on time-varying communication lower bounds) are not formalized as theorems.

## Module Map

| Module | Contents | Source sections |
|:--- |:--- |:--- |
| [Assumptions.lean](Papers/arxiv_2104_02596/Assumptions.lean) | Aggregate operators (`aggregateObj`, `aggregateGrad`, `agentAvg`, `consensusProj`), `IsSmoothStrongConvexFamily`, `IsDecentralizedMatrix`, `IsStaticWeightMatrix`, `IsGammaConnected`, `IsTimeVaryingWeightSeq`, `IsTimeVaryingWeightTriple`, `metropolisWeight`, and inexact smoothness/strong-convexity (`Lemma 1`) | Sections 1.1, 3.1 |
| [Algorithm.lean](Papers/arxiv_2104_02596/Algorithm.lean) | General `IsConsensusGossipMatrix`, `AccGTIterate`, `tvAccGTSeq`, `staticAccGTSeq`, agent-average recurrences, isolated-agent local computation (`Remark 5`), `IsNesterovStepSeq` (`Lemmas 4 and 8`), and inexact AGD telescoping descent (`Lemma 2`) | Sections 2.2, 2.3, 3.1, 3.2, 3.3 |
| [Chebyshev.lean](Papers/arxiv_2104_02596/Chebyshev.lean) | Graph Laplacian `I - W` spectral bounds, repaired `1 - σ ≤ λ_{m-1}(I - W)` and 4-cycle counterexample, shifted Chebyshev polynomial/matrix, three-term loop equivalence, and `0.65` contraction in `⌈√(2/(1-σ))⌉` steps | Section 2.4.1 |
| [StaticConsensus.lean](Papers/arxiv_2104_02596/StaticConsensus.lean) | Static consensus Lyapunov energy `accGTPhi`, geometric consensus bound (`Lemma 3`), and weighted consensus error sums (`Lemmas 4 and 5`) | Section 3.2 |
| [StaticConvergence.lean](Papers/arxiv_2104_02596/StaticConvergence.lean) | Static convergence (`Theorems 3 and 4`), static nodewise convergence (`Remark 3` specialization), consensus post-processing, and Chebyshev-accelerated static convergence (`Corollaries 1 and 2`) | Sections 2.3, 2.4.1, 3.2 |
| [TimeVaryingWindow.lean](Papers/arxiv_2104_02596/TimeVaryingWindow.lean) | Time-varying consensus energy `tvPhi`, abstract `IsTimeVaryingConsensusSeq`/`Triple`, and `γ`-step windowed Duhamel bounds (`Lemma 6`) | Section 3.3 |
| [TimeVaryingBlockConsensus.lean](Papers/arxiv_2104_02596/TimeVaryingBlockConsensus.lean) | Windowed maxima (`tvWindowMax{S,X,Y,Z}`), contraction factor `tvRho`, and block-wise geometric consensus contraction (`Lemma 7`) | Section 3.3 |
| [TimeVaryingConsensusSums.lean](Papers/arxiv_2104_02596/TimeVaryingConsensusSums.lean) | Spectral contraction bounds on `tvRho`, block-to-step reindexing, and cumulative consensus sum bounds (`Lemmas 8 and 9`) | Section 3.3 |
| [TimeVaryingConvergence.lean](Papers/arxiv_2104_02596/TimeVaryingConvergence.lean) | Initial gradient consensus bound (`Lemma 10`), time-varying convergence (`Theorems 1 and 2`), nodewise convergence (`Lemma 11` and `Remark 3`), and post-processing contraction (`Remark 2`) | Sections 2.2, 3.3 |
| [MultipleConsensus.lean](Papers/arxiv_2104_02596/MultipleConsensus.lean) | Multiple consensus subroutine `mcSubroutineSeq`, virtual weight matrices `mcVirtualWeight`, counterexample to `⌈γ/(1-σ_γ)⌉`, repaired `mcRepairedRounds`, and topology-independent outer rates (`Corollaries 3 and 4`) | Section 2.4.2 |
| [Witnesses.lean](Papers/arxiv_2104_02596/Witnesses.lean) | Section 2.1 primal equivalence `qu_s3_equiv_alg_s4`, Section 2.2 step-1 initialization, concrete `Fin 3 × EuclideanSpace ℝ (Fin 2)` networks and objectives, and joint theorem instantiations | Sections 2.1, 2.2, 2.3, 2.4.1, 2.4.2 |

## Shared Mathematical Libraries Used

Definitions and theorem statements are formulated over shared canonical carriers:
- `Mathlib.Analysis.Convex.Strong` (`StrongConvexOn`), `Mathlib.Analysis.Convex.DoublyStochasticMatrix` (`doublyStochastic`), `Mathlib.Analysis.CStarAlgebra.Matrix`, and `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` (`SimpleGraph`, `Connected`).
- `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.Norms.L2Operator`).
- `PaperLib.Optimization.FirstOrder.Smoothness` (`TauCeti.HasLipschitzGrad`), `PaperLib.LinearAlgebra.Matrix.ConsensusProjection` (`Matrix.completeConsensus`, `Matrix.kronIdMap`), `PaperLib.LinearAlgebra.Matrix.Substochastic`, `PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic` (`Matrix.transitionProd`), and `PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother` (`Polynomial.chebyshevResidualPoly`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2104_02596
lake exe axioms --module Papers.arxiv_2104_02596
```
