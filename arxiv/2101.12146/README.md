# Formalization of `arXiv:2101.12146v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Navneet Garg and Tharmalingam Ratnarajah, *"Low-complexity Rank-Efficient
Tensor Completion For Prediction And Online Wireless Edge Caching"* (`arXiv:2101.12146v3`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge Caching*
- **Author(s)**: Navneet Garg, Tharmalingam Ratnarajah
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.12146 (`arXiv:2101.12146v3`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

The mathematical models, definitions, constructions, algorithms, complexity bounds, Proposition 1,
and optimality results of `arXiv:2101.12146v3` (`newfile4TNSEreject.tex`)
are formalized under standard Lean axioms inside `namespace Papers.arxiv_2101_12146`, reusing
canonical upstream carriers (`Matrix.frobeniusInner`, `Matrix.frobeniusNorm`, `Matrix.nuclearNorm`,
`Matrix.CompactSVD`, `Order.topKFinset`, `Order.topKIndicator`, `Convexity.StdSimplex`, and
Bochner integration over `MeasureTheory.Measure`).

Empirical simulation plots on the MovieLens dataset in Section IV (Figures 3–6) are experimental
evaluations outside the scope of mathematical theorem proving, whereas the Relative Square Error
(`RSE`) metric (Eq. (19)), Algorithm 1–2 parameters, and concrete fourth-order multi-cell
separation and optimality witnesses are formalized. Four statement discrepancies in
`arXiv:2101.12146v3` are resolved with compiling counterexamples under all standing assumptions and
sharp repairs proved downstream, as detailed under `## Formalization Notes`.

## Formalization Notes

1. **Section II.B, Eq. (2b) (`newfile4TNSEreject.tex:430-435`, `arXiv:2101.12146v3`)**:
   Eq. (1) (`newfile4TNSEreject.tex:417`) defines the single-slot cache hit rate as
   $\mathcal{H}_{bt} = (\sum_{f,i \in \mathcal{F}} D_{fibt} \mathbf{c}_{bt}(f)) / (\sum_{f,i \in \mathcal{F}} D_{fibt})$,
   so $\mathbf{c}_{b,t+1}(f)$ in Eq. (2a) is weighted by the *primary* file share
   $(\sum_{i \in \mathcal{F}} D_{fib,t+1}) / (\sum_{f',i \in \mathcal{F}} D_{f'ib,t+1})$.
   Eq. (2b) instead writes $\sum_b \sum_{f \in \mathcal{F}} \mathbf{c}_{bt}(f) \mathbb{E}_D[(\sum_{i \in \mathcal{F}} D_{ifb,t+1}) / (\sum_{f,i \in \mathcal{F}} D_{ifb,t+1}) \mid \mathcal{D}_t]$
   with transposed file indices $D_{ifb,t+1}$ (matching $\bar{D}_{fbt}$ of Section II.C,
   `newfile4TNSEreject.tex:450`) and subscript $\mathbf{c}_{bt}(f)$ under $\arg\max_{\mathbf{c}_{b,t+1}}$.
   `Papers.arxiv_2101_12146.exists_asymmetric_expectedHitRate_ne_eq2b` constructs a 2-file,
   2-base-station probability-space counterexample with strictly positive slot requests where
   `expectedTotalCacheHitRate μ D c = 2` (uniquely maximizing Eq. (2a)) while `eq2bObjective μ D c = 0`
   (minimizing Eq. (2b)). Under file-index symmetry $D_{fib} = D_{ifb}$,
   `Papers.arxiv_2101_12146.expectedTotalCacheHitRate_eq_eq2b_of_symmetric` proves both objectives
   agree; in general, `Papers.arxiv_2101_12146.expectedTotalCacheHitRate_eq_sum_primary` proves the
   exact primary-share identity and
   `Papers.arxiv_2101_12146.multiBSMpcPlacement_optimal_expectedTotalCacheHitRate` /
   `Papers.arxiv_2101_12146.multiBSMpcPlacement_optimal_expectedTotalCacheHitRate_binary` prove
   Most-Popular Caching optimality for the true objective.

2. **Section II.C, Mean-Based Special Case (`newfile4TNSEreject.tex:472`, `arXiv:2101.12146v3`)**:
   Line 472 states $c_{bi} = 1 / d, \forall i = 1, \dots, d$, using Section II.D's circular-unfolding
   shift parameter $d$ rather than the linear-prediction order $M$ from Eq. (3) and Eq. (4a)–(4c).
   `Papers.arxiv_2101_12146.not_isLinearPredictionFeasible_const_inv` and
   `Papers.arxiv_2101_12146.exists_inv_shift_not_isLinearPredictionFeasible` exhibit $F = 2$,
   $M = 6$, $d = 1$ (from Section IV, `newfile4TNSEreject.tex:863-864`) with valid simplex columns
   where constant weights $1 / d$ give predicted share sum $6 \ne 1$, violating Eq. (4c). The sharp
   repair `Papers.arxiv_2101_12146.meanPredictionCoeffs` ($c_m = 1 / M$) satisfies
   `Papers.arxiv_2101_12146.isLinearPredictionFeasible_meanPredictionCoeffs` and is used in
   `Papers.arxiv_2101_12146.meanPredictionOperator` and
   `Papers.arxiv_2101_12146.onlineMeanPredictedDemand`. (In Eq. (3), Eq. (4b)–(4c), and line 470,
   $\bar{D}_{fbm}$ for $m = 1, \dots, M$ denotes the $M$ most recent window entries $t, \dots, t - M + 1$,
   indexed via `Papers.arxiv_2101_12146.predictionLagIndex`.)

3. **Section III.A.1, Max-Mode Selection Remark / Eq. (14) (`newfile4TNSEreject.tex:636-645`, `arXiv:2101.12146v3`)**:
   Lines 637–643 state that "the singular value of an unfolding is maximum when its dimensions are
   minimum", proposing $k^* = \arg\min_k \min\{\bar{I}_k, \bar{J}_k\}$ in Eq. (14) in place of
   $k^* = \arg\max_k \sigma_{\max}[(\nabla F)_{(k,d)}]$ (`newfile4TNSEreject.tex:606`).
   `Papers.arxiv_2101_12146.exists_fourthOrder_minDimMode_not_maxSingularValue` constructs a nonzero
   nonnegative fourth-order tensor on $(4, 4, 2, 2)$ with $d = 1$ whose minimum-dimension modes
   $k \in \{2, 3\}$ ($\min\{\bar{I}_k, \bar{J}_k\} = 2$) have $\sigma_{\max}(\mathcal{X}_{(k,1)}) = 1 < \sqrt{2} = \sigma_{\max}(\mathcal{X}_{(0,1)})$.
   The valid worst-case lower bound $\|\mathcal{X}\|_F^2 \le \min\{\bar{I}_k, \bar{J}_k\} \sigma_{\max}(\mathcal{X}_{(k,d)})^2$
   is proved in `Papers.arxiv_2101_12146.sq_frobeniusNorm_le_min_dim_mul_sq_unfoldMaxSingularValue`,
   and Algorithm 1 (`Papers.arxiv_2101_12146.tcaStep`) retains dominant singular-value mode selection
   `Papers.arxiv_2101_12146.tcaSelectMode`.

4. **Section III.A.4, Algorithm 1 `\Ensure` Bound (`newfile4TNSEreject.tex:759`, `arXiv:2101.12146v3`)**:
   Algorithm 1 (``) states `\Ensure`
   $\|\sum_{k=1}^N \llbracket \mathbf{U}_k \boldsymbol{\Sigma}_k \mathbf{V}_k^T \rrbracket_{(k,d)}\|_{TR} \le \beta$
   for arbitrary $\beta > 0$, alongside Proposition 1 (``,
   `newfile4TNSEreject.tex:739`), which holds unconditionally (`Papers.arxiv_2101_12146.tcaRun_indep_beta`
   and `Papers.arxiv_2101_12146.tcaTensor_tcaRun_indep_beta`) because unconstrained line search
   $\gamma = \max\{\bar{b} / \bar{a}, 0\}$ (Eq. (15c)) scales as $\beta^{-1}$.
   `Papers.arxiv_2101_12146.exists_fourthOrder_tcaRun_exceeds_beta` gives a nonzero $(2, 2, 2, 2)$
   tensor $\mathcal{T}$ ($d = 1$, $R = 1$, $n_{\max} = 1$) recovered by `tcaRun` for every
   $0 < \beta < 1$ with $\beta < 1 \le \|\mathcal{T}\|_{TR}$. The sharp step bound under unconstrained
   line search is proved in `Papers.arxiv_2101_12146.trLatentNuclearNorm_tcaStep_le`, while
   `Papers.arxiv_2101_12146.trLatentNuclearNorm_convexCombo_le` shows that convex-combination
   Frank-Wolfe updates $(1 - \eta)\mathcal{X} + \eta \mathcal{S}$ ($\eta \in [0, 1]$) preserve
   $\|\cdot\|_{TR} \le \beta$.

## Module Map

- [`Papers/arxiv_2101_12146.lean`](Papers/arxiv_2101_12146/): Root umbrella re-exporting all six
  paper modules.
- [`CircularUnfolding.lean`](Papers/arxiv_2101_12146/CircularUnfolding.lean): Section I tensor notations, fibers, and
  slices; Section II.D circular unfolding/folding and Frobenius inner-product preservation; Section
  II.E TR-latent nuclear norm `‖X‖_{TR}` with subadditivity and Frobenius bound; Section II.F/III.A
  masked completion objective `F(X)`, gradient, and Eq. (11); Section IV Relative Square Error
  (Eq. (19)).
- [`EdgeCachingHitRate.lean`](Papers/arxiv_2101_12146/EdgeCachingHitRate.lean): Sections II–II.B multi-cell binary and
  fractional cache placement constraints, fourth-order request tensor `RequestTensor` and its linear
  equivalence with order-4 tensors, single-slot cache hit rate (Eq. (1)), Bochner-integral
  conditional expected hit rate (Eq. (2a)–(2b)), single- and multi-BS Most-Popular Caching (MPC)
  optimality (`Order.topKFinset`/`Order.topKIndicator`), and asymmetric Eq. (2b) counterexample.
- [`LinearDemandPrediction.lean`](Papers/arxiv_2101_12146/LinearDemandPrediction.lean): Section II.C normalized file
  request shares `normalizedRequest`, temporal lag indexing, convex constrained least-squares
  linear demand prediction (Eq. (3), Eq. (4a)–(4c)), compactness and minimizer existence (`LP` and
  `MP` operators), `1/d` vs `1/M` counterexample, and periodic separation witness where `LP`
  strictly beats `MP`.
- [`ModifiedFrankWolfe.lean`](Papers/arxiv_2101_12146/ModifiedFrankWolfe.lean): Sections III.A.1–III.A.3 dominant
  singular value and TR-norm duality bound, rank-1 and multi-rank Frank-Wolfe directions
  (Eq. (12)–(13)), minimum-dimension unfolding bound and fourth-order counterexample to Eq. (14),
  exact nonnegative line search (Eq. (15a)–(15c)), and compression-free block-diagonal SVD factor
  updates and rank budgets (Eqs. (16a)–(18)).
- [`RankEfficientTCA.lean`](Papers/arxiv_2101_12146/RankEfficientTCA.lean): Sections III.A.4–III.A.5 Algorithm 1 (`TCA`),
  monotone descent of `completionObjective` and `RSE ≤ 1`, finite termination at rank `R`,
  Proposition 1 ($\beta$-invariance of every step and output state), sharp per-step TR-norm bound
  and fourth-order counterexample to Algorithm 1 `\Ensure`, convex-combination preservation, and
  time/space complexity bounds.
- [`OnlineCachingAlgorithm.lean`](Papers/arxiv_2101_12146/OnlineCachingAlgorithm.lean): Sections III.B & IV Algorithm 2
  online prediction and caching pipeline (`tcaCompleteRequestTensor`, `onlinePredictedDemand`,
  `onlineCachingStep`, `onlineCachingSchedule`), end-to-end $\beta$-invariance and fractional/binary
  hit-rate optimality, and joint fourth-order multi-cell non-vacuity witness (`RSE = 0`, `LP` beats
  `MP`, optimal binary placement achieving hit rate `1`).
