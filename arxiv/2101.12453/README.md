# A Companion Curve Tracing Method for Rank-Deficient Polynomial Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Companion Curve Tracing Method for Rank-deficient Polynomial Systems*
- **Author(s)**: Wenyuan Wu, Changbo Chen
- **Copyright**: Copyright © 2021 Wenyuan Wu, Changbo Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12453 (`arXiv:2101.12453`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization targets `arXiv:2101.12453v1` (`ex_article.tex`) and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module `Papers.arxiv_2101_12453` (`Papers/arxiv-2101.12453.lean`).

- **Formalized**: All mathematical definitions, propositions, lemmas, theorems, corollaries, algorithmic invariants, counterexamples, repaired convergence/residual statements, and rank-deficient curve examples in Sections 2–7 (including Proposition 2.1 repaired, Theorem 2.3 repaired, Lemma 2.4, Proposition 4.1, Lemma 5.1, Lemma 5.2, repaired error/residual bounds for Corollary 5.3, Corollary 5.4, and Corollary 5.5 / Eq. (5.3), Theorem 6.1 for arbitrary smooth embedded boundaryless submanifolds `M ⊆ ℝ^m`, Lemma 6.2, Corollary 6.3, Theorem 6.4, Algorithm 1 (`MoveTowardsTubularNeighborhood`), Proposition 6.5 (the symmetric tracing-matrix eigenbasis proposition) and tangent predictor, `CompanionCurveTracing` soundness, and all worked examples).
- **Numerical software runs and plots**: External floating-point runs of `Hom4PS-2.0` (numerical root counts in Section 3, Section 5 Example, and plotted continuation polygonal chains in Figures 1–8) are numerical visualization outputs outside the theorem scope; the underlying exact algebraic identities, elimination-ideal membership, unique positive root and singular-point witness (`ex709_exists_root`, `ex709_unique_pos_root`, `ex709_exists_singular_at_unique_pos_root`), matrix entry/eigenvalue intervals (`introEx_symmTracingMatrix_at_witness`), tangent alignment (`introEx_witness_tangent_alignment`), sum-of-squares bounds, and rank-deficiency properties are all formalized and proved.

## Module Mapping

| Source Section / Reference | Lean Module | Key Formalized Contents |
| :--- | :--- | :--- |
| Core definitions (Sections 2–6) | `Papers.arxiv_2101_12453.Defs` | `evalPoly`, `evalSys`, `realVariety`, `complexVariety`, `IsFullRowRankAt`, `HasNullityGeTwo`, `distSq`, `distProgram`, `penaltyMu`, `tikhonovObj`, `jacTransposeMul`, `criticalMap`, `criticalSys` |
| Embeddings & tracing matrix (Sections 2–6) | `Papers.arxiv_2101_12453.Embeddings` | `lineRestrictPoly`, `degreeIndex`, `shiftPoly`, `sysDegreeIndex`, `homogenizePoly`, `homogenizedSys`, `homogenizedMu`, `joinEuclid`, `embedPolyG`, `embedPolyH`, `embedProgramG`, `embedProgramH`, `lagrangianSys`, `symmTracingMatrix` |
| Section 2 | `Papers.arxiv_2101_12453.Preliminaries` | `exists_isMin_penaltyMu`, `criticalMap_preimage_nonempty`, `embedProgramG`/`embedProgramH`/`tikhonovObj` equivalences, `lemInf_counterexample_nonStrict`, `lemInf_repaired_strictLocalMin`, `thmEst2OpenSet`, `thmEst2_counterexample_degreeIndex`, `thmEst2_repaired_lojasiewicz`, `lojasiewicz_variety_rate_of_penaltyMu_le`, `thmEst2_repaired_strictLocalMin_lojasiewicz`, `thmEst2_repaired_curve_witness`, `lem_regular` |
| Section 4 | `Papers.arxiv_2101_12453.Emptiness` | `exists_isMin_homogenizedMu`, `homogenized_mem_realVariety_of_mem`, `prop_empty`, `ex639Poly_sos`, `ex639_homogenizedMu_gt_two`, `ex639_realVariety_empty`, `ex652_realVariety_empty`, `ex652_not_prop_empty` |
| Section 5 | `Papers.arxiv_2101_12453.Refinement` | `elimVarSys`, `detJacX`, `elimIdeal`, `lem_nonzeropoly`, `ex709PhiMvPoly`, `ex709EvalAtPoint`, `ex709_criticalSys_eq`, `ex709_criticalSys_tenFour`, `ex709Phi_mem_specialized_elimIdeal`, `ex709_singular_implies_ex709Phi_eq_zero`, `ex709_exists_root`, `ex709_unique_pos_root`, `ex709_exists_singular_at_unique_pos_root` |
| Section 5 (Lemma 5.2) | `Papers.arxiv_2101_12453.RootProbability` | `lem_prob` |
| Section 5 error estimates (Corollaries 5.3–5.5) | `Papers.arxiv_2101_12453.ErrorEstimates` (+ `ErrorEstimatesCounterexample`, `ErrorEstimatesRates`, `ErrorEstimatesResidual`) | `lojasiewicz_rate_of_penaltyMu_le`, `injOn_criticalMap_of_symmTracingMatrix_posDef`, `corEst3_counterexample`, `corEst3_repaired_lojasiewicz`, `corEst3_repaired_existsUnique_of_strictLocalMin`, `corEst3_repaired_witness`, `corEst3_repaired_curve_witness`, `corL780OpenSet`, `corL780_counterexample_degree`, `corL780_repaired_lojasiewicz`, `corEqRes_counterexample`, `corEqRes_repaired_lojasiewicz` |
| Section 6.1 (Theorem 6.1, Lemma 6.2) | `Papers.arxiv_2101_12453.TubularProjection` | `IsSimpleZero` (real and complex isolation/bijectivity), `thm_tubular` (all smooth embedded boundaryless submanifolds `M ⊆ ℝ^m`), `thm_tubular_realVariety`, `thm_tubular_expGraph_witness`, `thm_tubular_openInterval_witness`, `lem_regular2_affineZeroLocus`, `lem_regular2` |
| Section 6.1 (Corollary 6.3, Theorem 6.4) | `Papers.arxiv_2101_12453.TubularTracing` | `embedPolyH_variety_nonempty`, `cor_regular3`, `main_tubular_tracing` |
| Sections 6.1–6.3 (Algorithm 1, Proposition 6.5, `CompanionCurveTracing`) | `Papers.arxiv_2101_12453.Algorithm` | `mtnUpdate`, `mtnIterate`, `mtn_homotopy_invariant`, `mtn_homotopy_step`, `mtn_enters_open_neighborhood`, `mtn_restores_tubular_regularity`, `fderiv_criticalMap_eq_symmTracingMatrix`, `symmTracingMatrix_orthog_eigenbasis`, `criticalMap_tangent_predictor`, `companion_emptiness_guard`, `companion_backward_error`, `companion_tracing_step_soundness`, `algorithm_nonvacuity_cubic` |
| Section 3, Section 6.2, & Section 7 | `Papers.arxiv_2101_12453.Examples` | `introExPoly`, `introEx_symmTracingMatrix_at_witness`, `introEx_witness_tangent_alignment`, `laxMatrix`, `laxPoly_eq_prod_eigenvalues_sq`, `laxPoly_sos`, `lax_variety_eq`, `ex7_decomp`, `ex7_variety_eq`, `ex7_nullity_ge_three_on_variety`, `ex7_nonempty`, `ex8_elim_identity`, `ex8_nullity_ge_three_on_variety`, `ex8_point_mem`, `choiLam_abs_eq`, `choiLam_variety_eq` |

## Formalization Notes

Five statement discrepancies identified in Sections 2 and 5 of `arXiv:2101.12453v1` are documented with compiling Lean counterexamples and repaired statements below.

This document records statement discrepancies observed during the Lean 4 formalization of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`), together with Lean 4 counterexamples and repaired formulations proved under standard Lean axioms.

### 1. Local Minimum Convergence (Proposition 2.1)

- **Source statement** (Proposition 2.1, cited from Corollary 1 of Wu–Chen–Reid 2017): If $p$ is a local minimum of the constrained distance problem Eq. (2.1), then for sufficiently large $\beta$ there exists a local minimum $p'$ of the penalty function Eq. (2.2) arbitrarily close to $p$.
- **Discrepancy**: The claim does not hold in general for non-strict local minima of Eq. (2.1), even for smooth polynomial systems with $\mathfrak{a} \notin V_{\mathbb{R}}(f)$. On $f_0(x_1, x_2) = (x_1^2 + x_2^2 - 1)(1 + x_1^2)$ with $\mathfrak{a} = (0, 0) \notin V_{\mathbb{R}}(f_0)$, the entire unit circle is a global minimum of Eq. (2.1); in particular $p = (1, 0)$ is a local minimum, yet for every $\beta > 0$ no point $p'$ in the ball $\|p' - p\| < 1/2$ is a local minimum of Eq. (2.2) (off the circle, moving along the circle toward $x_1 = 0$ strictly reduces $1 + x_1^2$ and hence $\mu$; on the circle, $\nabla \mu(p') = p' - \mathfrak{a} \neq 0$).
- **Formalized counterexample & repair** (`Papers/arxiv-2101.12453/Preliminaries.lean`):
  - Counterexample: `Papers.arxiv_2101_12453.lemInf_counterexample_nonStrict`.
  - Repaired theorem: `Papers.arxiv_2101_12453.lemInf_repaired_strictLocalMin`, proved under the hypothesis that $p$ is a strict local minimizer (`Optimization.IsStrictLocalMinOn`) of squared distance to $\mathfrak{a}$ on $V_{\mathbb{R}}(f)$.

### 2. Degree-Index Convergence Rate (Theorem 2.3)

- **Source statement** (Theorem 2.3, cited from Theorem 5 of Wu–Chen–Reid 2017): For a random point $\mathfrak{a} \in \mathbb{R}^n$, if $p \in V_{\mathbb{R}}(f)$ attains a local minimal distance to $\mathfrak{a}$ and $I = \max_i \deg_{\mathrm{ind}}(f_i(x + p))$, then for sufficiently large $\beta$ there is a solution $p'$ of Eq. (2.3) satisfying $\|p' - p\| = O(\beta^{-1 / (2I - 1)})$.
- **Discrepancy**: Because the straight-line degree index (Definition 2.2) only probes vanishing orders along straight lines through $p$, it can strictly underestimate the true Łojasiewicz exponent along curved tangent branches, causing the $O(\beta^{-1/(2I - 1)})$ bound to fail on a nonempty open (positive-measure) set of parameter points $\mathfrak{a}$. For $f_0(x_1, x_2) = (x_1 - x_2^2)^2 + x_2^{10}$ at $p = (0, 0)$, one has $I = 4$ (so $2I - 1 = 7$), yet for every $\mathfrak{a}$ in the nonempty open box $(1/2, 1)^2$ (`thmEst2OpenSet`), one has $\mathfrak{a} \notin V_{\mathbb{R}}(f_0)$, $p$ uniquely minimizes distance on $V_{\mathbb{R}}(f_0)$, and for every $\beta \ge 1$ every solution $p'$ of Eq. (2.3) satisfies $\|p' - p\| \ge \frac{1}{10} \beta^{-1/19}$, directly refuting any bound of order $O(\beta^{-1/7})$.
- **Formalized counterexample & repair** (`Papers/arxiv-2101.12453/Preliminaries.lean`):
  - Counterexample: `Papers.arxiv_2101_12453.thmEst2_counterexample_degreeIndex` (with `thmEst2OpenSet`, `isOpen_thmEst2OpenSet`, `nonempty_thmEst2OpenSet`).
  - Repaired theorems: `Papers.arxiv_2101_12453.thmEst2_repaired_lojasiewicz` (pointwise bound $\|p' - p\| \le (2 \|p - \mathfrak{a}\| / c)^{1/(2\alpha - 1)} \beta^{-1/(2\alpha - 1)}$) and `Papers.arxiv_2101_12453.thmEst2_repaired_strictLocalMin_lojasiewicz` (bundled theorem for strict local minimizers on positive-dimensional varieties as well as isolated zeros, assuming the variety-distance Łojasiewicz inequality $\sum_i f_i(y)^2 \ge c_1 \operatorname{dist}(y, V_{\mathbb{R}}(f))^{2\alpha}$ and strict-min growth $\|q - \mathfrak{a}\|^2 - \|p - \mathfrak{a}\|^2 \ge c_2 \|q - p\|^{2\gamma}$ on $V_{\mathbb{R}}(f) \cap B(p, \delta)$, proving $\operatorname{dist}(p', V_{\mathbb{R}}(f)) = O(\beta^{-1/(2\alpha - 1)})$ and $\|p' - p\| = O(\beta^{-1/(2\gamma(2\alpha - 1))})$, witnessed on a rank-deficient 1D curve by `thmEst2_repaired_curve_witness`).

### 3. Uniqueness and Rate in Corollary 5.3

- **Source statement**: For a random point $\mathfrak{a} \in \mathbb{R}^n$ and sufficiently large $\beta$, there is a unique solution $p'$ of Eq. (2.3) satisfying $\|p' - p\| = O(\beta^{-1/(2I - 1)})$ with probability at least $1 - 1/(\beta - 1)$.
- **Discrepancy**: In addition to inheriting the degree-index exponent discrepancy of Theorem 2.3, uniqueness fails on a nonempty open set of generic parameter points $\mathfrak{a}$, because multiple local minima of $\mu$ near $p$ can exist for arbitrarily large $\beta$. For $f_0(x_1, x_2) = x_1^6 + (x_2^2 - x_1^3)^2$ ($p = (0, 0)$, $I = 6$), for every $\mathfrak{a}$ in the nonempty open rectangle $(1/2, 2) \times (-1/2, 1/2)$ and every $\beta \ge 500^{11}$, there exist at least two distinct local minima $p'_+, p'_-$ of $\mu$ solving Eq. (2.3) with $p'_{+,2} > 0$, $p'_{-,2} < 0$, and $\|p'_\pm - p\| \le 5 \beta^{-1/11}$.
- **Formalized counterexample & repair** (`Papers/arxiv-2101.12453/ErrorEstimatesCounterexample.lean`, `Papers/arxiv-2101.12453/ErrorEstimates.lean`):
  - Counterexample: `Papers.arxiv_2101_12453.corEst3_counterexample` (and supporting box geometry `corEst3OpenSet`, `corEst3_sysDegreeIndex`).
  - Repaired theorems: `Papers.arxiv_2101_12453.corEst3_repaired_lojasiewicz`, `Papers.arxiv_2101_12453.corEst3_repaired_existsUnique_of_strictLocalMin` (for `Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p` under the variety-distance Łojasiewicz inequality, local growth on $V_{\mathbb{R}}(f) \cap B(p, r)$, and positive definiteness of `symmTracingMatrix` on $B(p, r)$), together with isolated-zero witness `Papers.arxiv_2101_12453.corEst3_repaired_witness` and 1D rank-deficient curve witness `Papers.arxiv_2101_12453.corEst3_repaired_curve_witness`.

### 4. Homotopy Step Reduction Exponent (Corollary 5.4)

- **Source statement** (Corollary 5.4, noted in the following remark as Corollary 6 of Wu–Chen–Reid 2017): Halving $t_s = t / 2^s$ reduces the root error to $O(\tau^s \delta)$ with contraction factor $\tau = 2^{-1/(2d - 1)}$, where $d$ is the degree of $f$.
- **Discrepancy**: Replacing the local Łojasiewicz exponent by the polynomial degree $d$ fails on a nonempty open set of parameter points $\mathfrak{a}$. For the degree-$2$ system $f = \{x_1 - x_2^2, x_2 - x_3^2, x_1^2\}$ ($d = 2$, $2d - 1 = 3$) with $p = (0, 0, 0)$, for every $\mathfrak{a}$ in the nonempty open box $(1/2, 1)^3$ (`corL780OpenSet`), one has $\mathfrak{a} \notin V_{\mathbb{R}}(f)$, $p$ uniquely minimizes distance on $V_{\mathbb{R}}(f)$, every solution $p'$ of Eq. (2.3) for $\beta \ge 10^{15}$ satisfies $\|p' - p\| \ge \frac{1}{10} \beta^{-1/15}$, and along any step-halving sequence $t_s = t_0 / 2^s$ ($t_0 > 0$, $\beta_s = t_s^{-1}$) the error strictly exceeds $C (2^{-1/3})^s$ for all sufficiently large $s$.
- **Formalized counterexample & repair** (`Papers/arxiv-2101.12453/ErrorEstimatesRates.lean`):
  - Counterexample: `Papers.arxiv_2101_12453.corL780_counterexample_degree` (with `corL780OpenSet`, `isOpen_corL780OpenSet`, `nonempty_corL780OpenSet`, `corL780_max_totalDegree`, `corL780_variety_eq`).
  - Repaired theorem: `Papers.arxiv_2101_12453.corL780_repaired_lojasiewicz`, establishing the geometric reduction factor $\tau = 2^{-1/(2\alpha - 1)}$ in terms of the local Łojasiewicz exponent $\alpha \ge 1$.

### 5. Backward Residual Bound (Corollary 5.5 / Eq. (5.3))

- **Source statement**: For a local minimum $p'$ of $\mu$, the backward residual satisfies $\sum z_i^2 = O(\beta^{-(2I + 1)/(2I - 1)})$, deduced in the proof of Corollary 5.5 via the implication $\beta \sum z_i^2 + \|p' - \mathfrak{a}\|^2 \le \|p - \mathfrak{a}\|^2 \Rightarrow \beta \sum z_i^2 \le \|p' - p\|^2$.
- **Discrepancy**: The implication in the proof of Corollary 5.5 drops the linear term in $\|p' - p\|$: writing $p' - \mathfrak{a} = (p' - p) + (p - \mathfrak{a})$ gives $\|p - \mathfrak{a}\|^2 - \|p' - \mathfrak{a}\|^2 = -2\langle p' - p, p - \mathfrak{a}\rangle - \|p' - p\|^2 \le 2 \|p - \mathfrak{a}\| \|p' - p\|$, which is $O(\|p' - p\|)$ rather than $O(\|p' - p\|^2)$ whenever $p \neq \mathfrak{a}$. Already on the non-singular system $f(x) = x$ with $p = 0$, $\mathfrak{a} = 1$, and $I = 1$, the unique minimizer is $p' = (1 + \beta)^{-1}$, so $\|p - \mathfrak{a}\|^2 - \|p' - \mathfrak{a}\|^2 = (2\beta + 1)/(1 + \beta)^2 > \|p' - p\|^2$ and $\sum z_i^2 = (1 + \beta)^{-2}$, whereas Eq. (5.3) predicts $O(\beta^{-3})$ (indeed $\beta^3 \sum z_i^2 \to \infty$ as $\beta \to \infty$).
- **Formalized counterexample & repair** (`Papers/arxiv-2101.12453/ErrorEstimatesResidual.lean`):
  - Counterexample: `Papers.arxiv_2101_12453.corEqRes_counterexample`.
  - Repaired theorems: `Papers.arxiv_2101_12453.corEqRes_repaired_lojasiewicz` and `Papers.arxiv_2101_12453.corEqRes_repaired_of_lojasiewicz`, proving the sharp bound $\sum z_i^2 \le (2 \|p - \mathfrak{a}\| C) \beta^{-2\alpha / (2\alpha - 1)}$.

### Minor Typographical Notes (Section 4, Examples 1–2)

In Eq. (4.1) and Proposition 4.1, $\bar{\mu}$ includes the factor $1/2$ and the emptiness threshold is $\bar{\mu}_{\min} > 2$. In the prose and Examples 1–2 of Section 4, the displayed expressions omit the factor $1/2$ (evaluating $2 \bar{\mu}$, yielding the doubled sample value $28.6$, threshold $4$, and $\bar{\mu}(0, 1, 0) = 1$). `Papers/arxiv-2101.12453/Emptiness.lean` uses the exact definition Eq. (4.1) with the factor $1/2$ and threshold `2 < homogenizedMu`.
