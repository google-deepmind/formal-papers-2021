# Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network (`arXiv:2105.08324v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, symmetrical-geometry robust counterparts (polytope, ellipsoidal SOC, box), soft-margin and hard-margin Quantile-SVC kernel robust optimization (with Weighted Generalized Intersection Kernel, WGIK), Lemma 1, exact global optimization, monotone comparative statics, and the bisection power allocation algorithm from Wu, Liu, Yang, and Quek (`arXiv:2105.08324v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical statement discrepancies encountered while formalizing Weihua Wu, Runzi Liu, Qinghai Yang, and Tony Q. S. Quek, *"Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network"* (`arXiv:2105.08324v1`, compiled source `Nonpolyment_New.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry below includes a machine-checked counterexample theorem and a proved repair covering all downstream results.

---

### 1. Literal Dual Inequalities in Equations (14)--(15) and (27)--(28)

* **Source location**: `Nonpolyment_New.tex:256-264` (Equations (14)--(15)) and `Nonpolyment_New.tex:335-343` (Equations (27)--(28)), dualizing the unconstrained-`g` linear programs (13) and (26).
* **Note**: For the unconstrained uncertainty sets $\mathcal{P}, \mathcal{B} \subseteq \mathbb{R}^2$ (defined without $g \ge 0$ constraints in Equations (8) and (23)), the exact Lagrange dual constraint is the equality $-M^{\top} x = p$ rather than the inequality $-M^{\top} x \le p$; the literal inequality corresponds instead to robust feasibility on the nonnegative slice $\mathcal{P} \cap \mathbb{R}^2_+$ (respectively $\mathcal{B} \cap \mathbb{R}^2_+$). Without sign restrictions on $(\bar{g}, p)$, Equations (14)--(15) and (27)--(28) can be feasible while the primal robust inequality fails on the uncertainty set.
* **Counterexamples**:
  * `Papers.arxiv_2105_08324.exists_polytopeRobustDualConstraint_unconstrained_counterexample` ([`SymmetricRobust.lean`](Papers/arxiv_2105_08324/SymmetricRobust.lean))
  * `Papers.arxiv_2105_08324.exists_boxRobustDualConstraint_unconstrained_counterexample` ([`SymmetricRobust.lean`](Papers/arxiv_2105_08324/SymmetricRobust.lean))
* **Formalization**:
  * Exact unconstrained LP duals use equality $-M^{\top} x = p$: `forall_mem_polytopeSet_iff_exists_exactDual` and `forall_mem_boxSet_iff_exists_exactDual`.
  * Under physical D2D assumptions ($0 \le \bar{g}_d$, $0 \le \bar{g}_{c,d}$, $0 < \gamma_{\min}^d$, and $p_1 \le 0$ as holds for `powerVec`), the literal inequality constraints (15) and (28) force $\Gamma < \bar{g}_d$ (resp. $\Psi < \bar{g}_d$) and are equivalent to unconstrained robust feasibility: `exists_polytopeRobustDualConstraint_iff_exact_of_sign`, `exists_boxRobustDualConstraint_iff_exact_of_sign`, `polytopeAllocationFeasible_iff_robust`, and `boxAllocationFeasible_iff_robust`.

### 2. Ellipsoid Quantile Order $k_e^* = \lceil (1 - \delta) N \rceil$ in Equation (18)

* **Source location**: `Nonpolyment_New.tex:279-282` (Section III-B, above Equation (18)).
* **Note**: The text selects the quantile index $k_e^* = \lceil (1 - \delta) N \rceil$ using the channel estimation error coefficient $\delta$ instead of the outage probability tolerance $\varepsilon$ (contrasting with $1 - \varepsilon$ in Equations (11)--(12) and Section III-C). Whenever $\delta > \varepsilon$, the resulting ellipsoid covers only $1 - \delta < 1 - \varepsilon$ of the empirical sample.
* **Counterexample**:
  * `Papers.arxiv_2105_08324.ellipsoid_quantile_delta_counterexample` ([`SymmetricRobust.lean`](Papers/arxiv_2105_08324/SymmetricRobust.lean)), exhibiting a 4-point positive sample with $0 < \varepsilon < \delta < 1$ and positive radius $\Lambda > 0$ whose empirical coverage is strictly below $1 - \varepsilon$.
* **Formalization**: `calibratedEllipsoidRadius` calibrates at $1 - \varepsilon$, satisfying the $(1 - \varepsilon)$ empirical measure bound `empiricalFiniteMeasure_real_ellipsoidSet_ge`.

### 3. Loop Termination Guard and Strict Three-Way Branching in Algorithm 1

* **Source location**: `Nonpolyment_New.tex:394-403` (Algorithm 1, ``).
* **Note**:
  1. Line 394 writes `while p_k^d < P_max^d - \zeta`, where `p_k^d` is uninitialized on entry and remains bounded strictly below $P_{\max}^d - \zeta$ at every bisection midpoint whenever $p_d^* < P_{\max}^d - \zeta$ in Regime 1, so the `while` condition never becomes false.
  2. Lines 396--401 partition `p_m^c` using `p_m^c > P_max^c + \zeta`, `p_m^c < P_max^c - \zeta`, and `P_max^c - \zeta < p_m^c < P_max^c + \zeta`; the exact boundary values $p_m^c = P_{\max}^c \pm \zeta$ satisfy none of the three guards.
* **Counterexamples**:
  * `Papers.arxiv_2105_08324.literal_alg1_three_way_branch_gap` ([`BisectionAlgorithm.lean`](Papers/arxiv_2105_08324/BisectionAlgorithm.lean))
  * `Papers.arxiv_2105_08324.exists_literal_alg1_nontermination_and_branch_gap` ([`BisectionAlgorithm.lean`](Papers/arxiv_2105_08324/BisectionAlgorithm.lean)), exhibiting a valid Regime 1 D2D instance with $p_d^* = 1/3$ where `bisectMid G prm n < prm.pdMax - \zeta` for every $n \in \mathbb{N}$ and iteration $n = 2$ hits $p_m^c = P_{\max}^c + \zeta$.
* **Formalization**: `bisectStep` / `bisectIter` bisect $[0, P_{\max}^d]$ using the threshold `subproblemMaxPc G prm mid < prm.pcMax` with interval-width stopping rule $p_{n,\max}^d - p_{n,\min}^d \le \zeta$, achieving guaranteed bracketing (`bisectIter_brackets_optPd`), monotonic convergence with $O(2^{-n})$ throughput gap (`bisectIter_profileRate_mono_and_gap_le`), iteration bound $\lceil \log_2(P_{\max}^d / \zeta) \rceil$ (`bisectIter_width_le_of_iterBound_le`), and the 17-iteration certificate at $P_{\max}^d = 0.1\,\mathrm{W}, \zeta = 10^{-6}$ (`bisection_seventeen_iters_at_twenty_dBm`).

### 4. Boundary Sphere Implication in Equations (36) and (54)

* **Source location**: `Nonpolyment_New.tex:475` (Equation (36)) and `Nonpolyment_New.tex:668` (Section V-A, below Equation (54)).
* **Note**: Equation (36) writes $\|\phi(\xi_i) - \rho\|^2 = R^2 \to 0 < \lambda_i < C, 0 < \eta_i < C$ (and Section V-A writes that any boundary sample $\|\phi(\xi_i) - \rho\|^2 = R^2$ must have $\lambda_i > 0$). Complementary slackness forces $\lambda_i = 0$ on the strict interior and $\|\phi(\xi_i) - \rho\|^2 = R^2$ whenever $0 < \lambda_i < C$ (resp. $\lambda_i > 0$ in the hard-margin case), whereas a degenerate point on the sphere boundary can still carry multiplier $\lambda_i = 0$.
* **Counterexamples**:
  * `Papers.arxiv_2105_08324.exists_svc_kkt_boundary_zero_multiplier` ([`SoftSVC.lean`](Papers/arxiv_2105_08324/SoftSVC.lean))
  * `Papers.arxiv_2105_08324.exists_hard_svc_kkt_boundary_zero_multiplier` ([`QuantileSVC.lean`](Papers/arxiv_2105_08324/QuantileSVC.lean))
* **Formalization**: Sound forward KKT implications `IsSVCKKT.interior_eq`, `IsSVCKKT.boundary_eq`, `IsSVCKKT.outlier_eq`, and `IsHardSVCKKT.support_sq_norm_eq`.

### 5. Strict Inequality in Outlier Fraction Bound (38) When $\mathcal{B}_v = \emptyset$

* **Source location**: `Nonpolyment_New.tex:486` (Equation (38)).
* **Note**: Equation (38) states $1 > n_{\mathrm{out}} C$ unconditionally; however, when the boundary support vector set $\mathcal{B}_v = \{i \mid 0 < \lambda_i < C\}$ is empty, every support vector can be an outlier ($\lambda_i = C$), giving $n_{\mathrm{out}} C = 1$.
* **Counterexample**:
  * `Papers.arxiv_2105_08324.exists_svc_kkt_boundary_empty_equality_witness` ([`SoftSVC.lean`](Papers/arxiv_2105_08324/SoftSVC.lean)), exhibiting a 3-point soft-margin KKT tuple with $\mathcal{B}_v = \emptyset$, three outliers, and $n_{\mathrm{out}} C = 1$.
* **Formalization**: Unconditional non-strict bound $n_{\mathrm{out}} C \le 1$ (`svcOutlierSet_card_mul_le_one`) and strict inequality $n_{\mathrm{out}} C < 1$ under $\mathcal{B}_v \neq \emptyset$ (`svcOutlierSet_card_mul_lt_one_of_boundary_nonempty`), both yielding $n_{\mathrm{out}} \le \varepsilon N$ and $(1 - \varepsilon) N \le n_{\mathrm{in}}$ when $C = (\varepsilon N)^{-1}$.

### 6. Empirical Sample Covariance Formula in Equation (42)

* **Source location**: `Nonpolyment_New.tex:506` (Equation (42)).
* **Note**: Equation (42) writes $\Sigma = \frac{1}{N-1}\bigl[\sum_{i=1}^{N-1} \xi_i \xi_i^{\top} - \frac{1}{N-1}(\sum_{i=1}^N \xi_i)(\sum_{i=1}^N \xi_i)^{\top}\bigr]$, truncating the first sum to $N - 1$ instead of $N$ and dividing the outer-product mean correction by $N - 1$ instead of $N$. This fails positive semidefiniteness even on constant nonzero samples.
* **Counterexample**:
  * `Papers.arxiv_2105_08324.exists_eq42CovLiteral_not_posSemidef` ([`KernelRobust.lean`](Papers/arxiv_2105_08324/KernelRobust.lean)), showing a constant 2-sample family whose literal Equation (42) matrix has quadratic form $-3 < 0$.
* **Formalization**: `besselSampleCov` uses the standard Bessel-corrected sample covariance, proved equal to $\frac{1}{N-1}\bigl(\sum_{i=1}^N \xi_i \xi_i^{\top} - \frac{1}{N}(\sum_{i=1}^N \xi_i)(\sum_{i=1}^N \xi_i)^{\top}\bigr)$ for $N > 1$ (`besselSampleCov_eq_sum_sub`) and unconditionally positive semidefinite (`posSemidef_besselSampleCov`).

### 7. Dual QP Convexity vs. Strict Positive Definiteness in Line 509 / Equation (43)

* **Source location**: `Nonpolyment_New.tex:509-512` (Section IV-A, Equation (43)).
* **Note**: The text states that the dual QP (35) is convex only when $K \succ 0$ and selects $\Xi_k > \max_i q_k^{\top} \xi_i - \min_i q_k^{\top} \xi_i$ to guarantee $K \succ 0$. In fact, positive semidefiniteness $K \succeq 0$ suffices for convexity of the dual objective (35), and the range condition (43) guarantees only $K \succeq 0$, not strict positive definiteness $K \succ 0$ (even for distinct sample points).
* **Counterexample**:
  * `Papers.arxiv_2105_08324.exists_d2dWgik_range_lt_posSemidef_not_posDef` ([`KernelRobust.lean`](Papers/arxiv_2105_08324/KernelRobust.lean)), lifted from `RKHS.wgikMatrixKernel_posSemidef_not_posDef_unitSquare` (`PaperLib/Analysis/PositiveDefinite/IntersectionKernel.lean`) on the four unit-square vertices with $Q = I_2$ and $\Xi = (10, 10)$.
* **Formalization**: `convexOn_svcDualMinObj_of_posSemidef` establishes global convexity of the dual objective from $K \succeq 0$, and `posSemidef_gramMatrix_d2dWgikKernel_of_range_lt` (together with `posSemidef_gramMatrix_d2dWgikKernel_of_col_range_lt_of_isSymm`) derives $K \succeq 0$ from the interval-width criterion (43).

### 8. Unsquared Norm Score in Equations (55)--(56) and Training-Coverage Clarification in Line 760

* **Source location**: `Nonpolyment_New.tex:674-678` (Equations (55)--(56)) and `Nonpolyment_New.tex:760` (Section V-B).
* **Note**:
  1. Equation (55) defines $t_{\mathrm{svc}}(\xi_l) = \|\phi(\xi_l) - \rho\|$ without squaring, then sets $R^2 = t_{\mathrm{svc}}^{(n_\varepsilon)}(\xi_{l_\varepsilon})$; Equation (56) also omits the squared norm, writing $\phi(g) - \rho \le R^2$. Calibrating $R^2$ from the unsquared norm causes empirical coverage inside $\|\phi(\xi_i) - \rho\|^2 \le R^2$ to drop strictly below $1 - \varepsilon$ when sample distances exceed $1$.
  2. Line 760 states that the 2D Quantile-SVC polytope cannot cover the uncertain CSI samples with confidence $1 - \varepsilon$. While out-of-sample test coverage can fall below $1 - \varepsilon$ (or training coverage can fail under the unsquared literal score in (55)), under any constant-diagonal WGIK feature realization with the squared score $\|\phi(g) - \rho\|^2$, the 2D WGIK polytope matches the feature-space sphere and always covers at least $1 - \varepsilon$ of the training sample.
* **Counterexample & Formal Clarification**:
  * `Papers.arxiv_2105_08324.exists_quantileSvc_unsquared_coverage_failure` ([`QuantileSVC.lean`](Papers/arxiv_2105_08324/QuantileSVC.lean))
  * `Papers.arxiv_2105_08324.quantileSvc_wgikPolytope_empirical_coverage_ge` ([`BisectionAlgorithm.lean`](Papers/arxiv_2105_08324/BisectionAlgorithm.lean))
* **Formalization**: `quantileSvcScore φ ρ g = ‖φ g - ρ‖ ^ 2` guarantees $(1 - \varepsilon)$ empirical training coverage (`quantileSvcRadius_empirical_coverage_ge`) and exact equivalence with the 2D WGIK polytope (`quantileSvc_uncertaintySet_eq_wgikPolytopeSet_of_kernel`).

## Source & Attribution

- **Title**: *Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network*
- **Author(s)**: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q. S. Quek
- **Copyright**: Copyright © 2021 Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q. S. Quek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08324 (`arXiv:2105.08324v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled mathematical models, equations, feasibility bridges, convexity/non-concavity properties, strong LP and SOC dualities, SVDD/SVC and WGIK KKT/kernel results, Lemma 1 across every formulation (including the original chance-constrained Problem (5)), exact two-regime global optimality and uniqueness (`gdB > 0`), 1D unimodality, monotone comparative statics, repaired Algorithm 1 convergence bounds (including the 17-iteration certificate at `20 dBm = 0.1 W`, `ζ = 10⁻⁶`), and formal counterexamples/repairs for all source discrepancies documented in [Formalization Notes](#formalization-notes) are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section V-B empirical Monte Carlo channel simulations and numerical plots (WINNER+ B1 / Rayleigh fading experiments) are non-formal empirical evaluations outside the theorem scope.
- **Source notation notes**:
  - Equation (1) (`Nonpolyment_New.tex:165`) writes `g_d = h_d β_d ϖ D^{-ι} ≜ |h_d|^2 α_d` while calling `h_d` the fast-fading power component; `SystemModel.lean` uses `channelPowerGain` for `|h_d|^2 α_d`, matching Equations (2)--(4).
  - Equation (24) (`Nonpolyment_New.tex:318`) overloads `i` for both sample index and coordinate index; `boxScore` cleanly separates them.
  - Line 511 writes `\Pi_k` for `\Xi_k`, line 529 repeats `\mathbf{v}_1` and writes `\mathcal{S}_v(\mathcal{N})` for `\mathcal{S}_\epsilon(\mathcal{N})`, line 574 writes `\bm\upsilon_i` for `\bm\varphi_i`, line 585 writes `Q = \Sigma^{1/2}` instead of `Q = \Sigma^{-1/2}`, line 690 writes `(57)` for `(52)--(57)`, and Figures 11--16 captions write `\gamma_{min}^c` for `\gamma_{min}^d`.
  - Line 509 / Equation (43) writes `q_k` as the column vector of `Q`, matching `(Q *ᵥ ξᵢ) k` when `Q = Σ^{-1/2}` is symmetric (`posSemidef_gramMatrix_d2dWgikKernel_of_col_range_lt_of_isSymm`).

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

- [`PaperLib/Analysis/PositiveDefinite/IntersectionKernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PositiveDefinite/IntersectionKernel.lean) (`RKHS`): general positive-semidefiniteness theory for 1D min/max-min kernels, shifted intersection kernels (sharp half-span and oscillation bounds), matrix-projected WGIK, and the four-corner unit-square non-strictness counterexample.
- [`PaperLib/Optimization/NonlinearProgramming/SupportVectorDomain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/SupportVectorDomain.lean) (`Optimization`): coordinate-free, dimension-free theory of soft-margin and hard-margin SVDD/SVC (exact primal-dual gap, strong duality, KKT existence via polyhedral QP, outlier/support bounds, constant-diagonal kernel equivalence, and concrete `Fin 3` witnesses).

### Paper Formalization Modules (`Papers/arxiv_2105_08324/`, `namespace Papers.arxiv_2105_08324`)

- [`Papers/arxiv_2105_08324.lean`](Papers/arxiv_2105_08324/): root umbrella re-exporting all paper modules.
- [`SystemModel.lean`](Papers/arxiv_2105_08324/SystemModel.lean): channel power gains, additive fast-fading error model, cellular/D2D SINRs and Shannon rate, chance-constrained Problem (5) bridged to `ChanceConstrained.IsMeasureJCCFeasible`, affine reformulation `powerVec` (Problem (6)), HPR chance guarantee (Eq. (7)), sample mean and empirical quantile calibration (Eqs. (9)--(12)), and a 4-sample non-vacuity witness.
- [`SymmetricRobust.lean`](Papers/arxiv_2105_08324/SymmetricRobust.lean): polytope, ellipsoidal SOC, and box uncertainty sets (Eqs. (8)--(28)), exact strong LP and Cauchy–Schwarz / `ProperCone.secondOrderCone` dualities, inclusion hierarchy `polytopeSet ⊆ ellipsoidSet ⊆ boxSet`, source discrepancy counterexamples for Eqs. (14)--(15), (18), and (27)--(28), and joint non-vacuity witness.
- [`SoftSVC.lean`](Papers/arxiv_2105_08324/SoftSVC.lean): soft-margin SVC primal/dual QP, Lagrangian elimination, KKT existence (`exists_svc_kkt`), dual convexity under `K.PosSemidef`, outlier/inlier/support bounds (Eqs. (31)--(40)), and counterexamples for Eqs. (36) and (38).
- [`KernelRobust.lean`](Papers/arxiv_2105_08324/KernelRobust.lean): Bessel-corrected sample covariance (`besselSampleCov`), inverse square-root whitening (`Matrix.PosDef.invSqrt`), WGIK positive-semidefiniteness and Kolmogorov RKHS realization, WGIK polytope strong LP duality (Eqs. (41)--(50)), covariance/positive-definiteness counterexamples (Eq. (42), line 509), and a concrete `N = 3` WGIK–SVC–chance-feasibility witness.
- [`QuantileSVC.lean`](Papers/arxiv_2105_08324/QuantileSVC.lean): hard-margin Quantile-SVC KKT existence, outage-tolerance invariance of dual variables and support sets (`hardSvc_dual_eps_invariant`), repaired squared-distance quantile score, calibrated `(1 - ε)` coverage, robust LP duality (Eqs. (52)--(57)), and counterexamples for Section V-A / Eqs. (55)--(56).
- [`PowerAllocation.lean`](Papers/arxiv_2105_08324/PowerAllocation.lean): unified feasibility predicates for Problems (6), (29), (51), and (57), dual equivalences, joint convexity of all feasible power sets, formal non-concavity of the joint Shannon throughput (`not_concaveOn_cellularRate`), and fixed-`pd` Subproblem (30) concavity and attainment.
- [`GlobalOptimum.lean`](Papers/arxiv_2105_08324/GlobalOptimum.lean): Lemma 1 across all formulations and Problem (5), exact two-regime global optimizer `(optPc, optPd)`, uniqueness under `gdB > 0`, 1D unimodality (`profileRate`), and monotone comparative statics for nested uncertainty sets, symmetric geometries, and Quantile-SVC `ε`.
- [`BisectionAlgorithm.lean`](Papers/arxiv_2105_08324/BisectionAlgorithm.lean): Subproblem (30) regime oracle, repaired interval-halving bisection algorithm (Algorithm 1) with bracket invariant, `O(2⁻ⁿ)` rate-gap bound, iteration complexity bound, 17-iteration certificate at `20 dBm`, literal Algorithm 1 counterexamples, and 2D Quantile-SVC polytope training coverage/shrinkage.

## Documentation

- [Formalization Notes](#formalization-notes): detailed comparison of literal source discrepancies, counterexample theorems, and proved repairs.
