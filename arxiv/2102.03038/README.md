# Bounds and Heuristics for Multi-Product Personalized Pricing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guillermo Gallego and Gerardo Berbeglia, *Bounds and Heuristics for Multi-Product Personalized Pricing* (`arXiv:2102.03038v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Guillermo Gallego and Gerardo Berbeglia, *Bounds and Heuristics for Multi-Product Personalized Pricing* (`arXiv:2102.03038v2`, `PPV9.tex`), together with the corresponding compiling counterexamples and amended statements in `Papers/arxiv_2102_03038/`.

### 1. Differentiable Jacobian Sign and Weak-vs-Strict Monotonicity (Section 2, line 169)

- **Source statement**: In the differentiable remark following Proposition 1 (`PPV9.tex`, line 169), the text states that under `P1` we have $\partial d_i(p)/\partial p_k \le 0$ for all $i \ne k$, and that together weak `P1` and weak `P2` imply $\nabla d(p)$ is a P-matrix with non-negative inverse and injective demand function $d$.
- **Note**:
  1. By `P1` ($d_i(p)$ weakly increasing in $p_k$ for $k \ne i$), the off-diagonal partial derivatives satisfy $\partial d_i(p)/\partial p_k \ge 0$, so $-\nabla d(p)$ (rather than $\nabla d(p)$) is a Z-matrix.
  2. Weak `P1` and weak `P2` allow $\nabla d(p) = 0$ (constant demand), which is singular and non-injective. Under strict aggregate monotonicity $\sum_i f_i \, \partial d_i(p)/\partial p_k < 0$ for every $k$ (with $f > 0$), $-\nabla d(p)$ is a strictly column-diagonally dominant Z-matrix, hence a nonsingular M-matrix whose inverse $(-\nabla d(p))^{-1}$ has non-negative entries and for which $d$ is globally injective on every coordinate rectangle.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2102_03038.exists_weakSubstitutes_aggregateMonotone_not_injective` in `Papers/arxiv_2102_03038/Factors.lean`.
  - Amended theorems: `Papers.arxiv_2102_03038.neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone`, `Papers.arxiv_2102_03038.inv_jacobian_nonpos_of_strictAggregateMonotone`, and `Papers.arxiv_2102_03038.injectiveOn_Icc_of_strictAggregateMonotone` in `Papers/arxiv_2102_03038/Factors.lean`.

### 2. Multiplicative Ratio Triangle Inequality and FPF Approximation Factor (Section 3, lines 205–207)

- **Source statement**: Section 3 (`PPV9.tex`, lines 205–207) defines the edge distance between segments $j$ and $l$ on product $i$ as $\max(\bar{p}_{ij}, \bar{p}_{il}) / \min(\bar{p}_{ij}, \bar{p}_{il})$ (written $p^*_{il}$ in line 205), states that this distance satisfies the triangle inequality, and cites Gonzalez (1985) and Hochbaum–Shmoys (1985) for a 2-factor polynomial-time approximation to minimizing $\max_k \rho^*(M_k)$.
- **Note**: The raw multiplicative ratio $D(j, l) = \max_i \max(\bar{p}_{ij}, \bar{p}_{il}) / \min(\bar{p}_{ij}, \bar{p}_{il})$ satisfies the *multiplicative* triangle inequality $D(j, r) \le D(j, l) D(l, r)$, so $\ln D(j, l)$ is a pseudometric. Raw $D$ itself fails the additive triangle inequality (e.g., on $(1), (3), (9)$ where $D(1, 9) = 9 > 3 + 3 = D(1, 3) + D(3, 9)$), and Farthest-Point-First (FPF) achieves a 2-approximation in log-ratio space ($\ln \rho^*(P_{\mathrm{FPF}}) \le 2 \ln \rho^*(P)$, i.e., $\rho^*(P_{\mathrm{FPF}}) \le \rho^*(P)^2$ and $1 + \ln \rho^*(P_{\mathrm{FPF}}) \le 2(1 + \ln \rho^*(P)) - 1$), rather than $\rho^*(P_{\mathrm{FPF}}) \le 2 \rho^*(P)$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2102_03038.clustering_pairwiseMaxRatio_not_triangle` and `Papers.arxiv_2102_03038.clustering_fpf_not_two_approx_raw` in `Papers/arxiv_2102_03038/Clustering.lean`.
  - Amended bounds: `Papers.arxiv_2102_03038.clustering_fpf_log_two_approx`, `Papers.arxiv_2102_03038.clustering_fpf_boundFactor_approx`, and `Papers.arxiv_2102_03038.optPersonalizedProfit_le_fpf_bound_mul` in `Papers/arxiv_2102_03038/Clustering.lean` (via `Optimization.logRatioPseudoMetric` in `PaperLib/Optimization/Combinatorial/MinimaxClustering.lean`).

### 3. M-Matrix Order Preservation and Unconstrained vs. LCP Linear Demand (Section 4.1, lines 246–262)

- **Source statement**:
  1. Corollary 2 (`PPV9.tex`, lines 246, 250) states that if $B_j$ is an M-matrix for every $j \in M$, then $B_j f \ge 0$ (and hence Theorem 1) holds for *every* positive vector $f > 0$, arguing that $f \ge \varepsilon B_j^{-1} e$ implies $B_j f \ge \varepsilon e > 0$.
  2. Lines 253 and 262 treat the raw unconstrained quadratic objectives $\mathcal{R}^f_{\mathrm{raw}} = \max_{q \ge 0} q f'(a - q B f)$ and $\mathcal{R}^*_{\mathrm{raw}} = \max_{p \ge 0} p'(a - B p)$ as already satisfying $\bar{\mathcal{R}} \le \beta \mathcal{R}^f_{\mathrm{raw}} \le \beta \mathcal{R}^*_{\mathrm{raw}}$ prior to solving the linear complementarity problem (LCP).
- **Note**:
  1. Because a nonsingular M-matrix $B_j$ has non-positive off-diagonal entries, left-multiplying an entrywise inequality $f \ge \varepsilon B_j^{-1} e$ by $B_j$ does not preserve the coordinatewise order; $B_j f \ge 0$ must be assumed explicitly.
  2. When $q f$ leaves the non-negative demand region $P_j = \{p \ge 0 : a^j - B_j p \ge 0\}$, negative raw demand entries in $a^j - B_j (q f)$ violate `A1` and can make $\bar{\mathcal{R}} > \beta \mathcal{R}^f_{\mathrm{raw}}$ even when $B_j = I$ and $B_j f > 0$. Replacing raw linear demand with the representative-consumer LCP demand $d^{\mathrm{LCP}}_j(p) = a^j - B_j(p - y^j(p))$ restores `P1`, `P2`, `A1`, and $\bar{\mathcal{R}} \le \beta \mathcal{R}^f_{\mathrm{LCP}} \le \beta \mathcal{R}^*_{\mathrm{LCP}}$ globally on $\mathbb{R}^n_{\ge 0}$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2102_03038.exists_isNonsingularMMatrix_mulVec_neg` and `Papers.arxiv_2102_03038.exists_rawLinearDemand_violates_theorem1` in `Papers/arxiv_2102_03038/LinearDemand.lean`.
  - Amended theorems: `Papers.arxiv_2102_03038.linearDemand_theorem1_on_positiveRegion` in `Papers/arxiv_2102_03038/LinearDemand.lean` and `Papers.arxiv_2102_03038.repConsumerDemand_theorem1` in `Papers/arxiv_2102_03038/LinearDemandLCP.lean`.

### 4. Concavity Anchoring at Zero for M-Matrix Bundle Valuations (Section 4.3, line 334)

- **Source statement**: Section 4.3 (`PPV9.tex`, line 334) considers $d(p) = a - B p$ with $B$ an M-matrix, $v = B^{-1} a$, $p^* = v / 2$, and $f_i = i$ ($i \in \{1, \dots, n\}$), stating that if $v_i$ is increasing and concave then $q_{\min} = v_n / n$ and $q_{\max} = v_1$, yielding $\beta = 1 + \ln(n v_1 / v_n)$.
- **Note**: Discrete concavity on $\{1, \dots, n\}$ alone does not make the average per-unit valuation $v_i / i$ decreasing unless the concave extension is non-negative at $0$ ($v_0 \ge 0$, so $v_i / i \ge v_k / k$ for $1 \le i \le k \le n$). For example, $(v_1, v_2) = (1, 3)$ is strictly increasing and concave on $\{1, 2\}$ (corresponding to $v_0 = -1 < 0$), yet $v_1 / 1 = 1 < 3 / 2 = v_2 / 2$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2102_03038.exists_increasing_concave_without_zero_anchor_spread_counterexample` in `Papers/arxiv_2102_03038/NonlinearAndBundling.lean`.
  - Amended theorems: `Papers.arxiv_2102_03038.antitone_div_succ_of_discreteConcave` and `Papers.arxiv_2102_03038.linearDemand_mMatrix_bundleSize_spread` in `Papers/arxiv_2102_03038/NonlinearAndBundling.lean`.

### 5. Weak-Substitutes Sign Typo in Corollary 4 (Section 4.3, line 339)

- **Source statement**: Corollary 4 (`PPV9.tex`, line 339) writes "$d_{ij}(p)$ is decreasing in $p_k, k \ne i$" as the first hypothesis for the bundle-size linear versus non-linear pricing bound.
- **Note**: As stated in the surrounding text (lines 332 and 336, and `P1` on line 163), $d_{ij}(p)$ must be weakly *increasing* in $p_k$ for $k \ne i$ (weak substitutes); when $d_{ij}(p)$ is strictly decreasing in $p_k$ ($k \ne i$), condition `A1` fails.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2102_03038.exists_corollary4_decreasing_typo_violates_A1` in `Papers/arxiv_2102_03038/NonlinearAndBundling.lean`.
  - Amended theorem: `Papers.arxiv_2102_03038.corollary4_nonlinearPricing_vs_linearPricing` in `Papers/arxiv_2102_03038/NonlinearAndBundling.lean`.

## Source & Attribution

- **Title**: *Bounds and Heuristics for Multi-Product Personalized Pricing*
- **Author(s)**: Guillermo Gallego, Gerardo Berbeglia
- **Copyright**: Copyright © 2021 Guillermo Gallego, Gerardo Berbeglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03038 (`arXiv:2102.03038v2`); arXiv econ.TH (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, assumptions, propositions, theorems, corollaries, and worked examples in `PPV9.tex` (`arXiv:2102.03038v2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Computational experiment plots (`Figures 1–5`) are empirical simulations and are outside the formal mathematical scope.

Five minor statement discrepancies in `arXiv:2102.03038v2` are documented in `## Formalization Notes`, together with compiling counterexamples and amended theorem statements in the modules below.

## Module Map

### Shared Library Extension (`PaperLib`)

- `PaperLib/Optimization/Combinatorial/MinimaxClustering.lean` — Finite-set minimax-diameter clustering, Farthest-Point-First (FPF) 2-approximation in general pseudometric spaces, multiplicative pairwise price-ratio bounds, and the symmetric log-ratio pseudometric bridge.

### Paper Formalization (`Papers.arxiv_2102_03038`)

- `Papers/arxiv_2102_03038.lean` — Root module re-exporting all formalization submodules.
- `Papers/arxiv_2102_03038/Basic.lean` — Section 2 (lines 75–155): profit functionals, pricing hierarchy `R^f ≤ R^* ≤ R̄`, filtered demand `G(q)`, factor demand `H(q)`, Theorem 1 (``), continuum tightness construction, box-constrained Corollary 1, and the finite decreasing price-grid bound and tightness.
- `Papers/arxiv_2102_03038/Factors.lean` — Section 2 (lines 159–195) & Appendix (lines 384–401): Proposition 1 (``, `P1 + P2 → A1`), differentiable Jacobian M-matrix and injectivity analysis, diagonal price scaling, economic and robust single factors, and Theorem 2 (``).
- `Papers/arxiv_2102_03038/Clustering.lean` — Section 3 (``, lines 198–208): `K`-cluster single-factor and robust pricing bounds, same-product graph ratio equivalence, and Farthest-Point-First 2-approximation in log-ratio space.
- `Papers/arxiv_2102_03038/LinearDemand.lean` — Section 4.1 (``, lines 232–251): representative consumer quadratic utility, unconstrained linear demand `a - B p`, and Corollary 2 on the nonnegative demand region.
- `Papers/arxiv_2102_03038/LinearDemandLCP.lean` — Section 4.1 (lines 234, 253–264): representative consumer linear complementarity (LCP) demand, Proposition 2 (`pᵀ d_LCP(p) = pᵀ d_lin(p) + pᵀ B y ≥ pᵀ d_lin(p)`), global single-factor guarantees under LCP adjustment, and the multi-segment joint LCP program.
- `Papers/arxiv_2102_03038/MNL.lean` — Section 4.2 (lines 293–305): Latent Class Multinomial Logit (LC-MNL) demand, Jacobian formula, exact `P2` characterization, equal-sensitivity equivalence of economic and robust factors to uniform pricing, and Corollary 3.
- `Papers/arxiv_2102_03038/NonlinearAndBundling.lean` — Sections 4.3–4.4 (lines 331–361): linear versus non-linear bundle-size pricing (Corollary 4 and M-matrix valuation spread) and bundle-size, component, and uniform pricing approximations to mixed bundling.
- `## Formalization Notes` — Summary of statement discrepancies in `arXiv:2102.03038v2` and their formal counterexamples and repairs.
