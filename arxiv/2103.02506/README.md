# Stochastic Cutting Planes for Data-Driven Optimization (`arXiv:2103.02506v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Dimitris Bertsimas and Michael Lingzhi Li, *"Stochastic Cutting Planes for Data-Driven Optimization"* (`arXiv:2103.02506v1`, 2021-03-03; compiled source `Stochastic_Cutting_Planes.tex`).

All formal definitions, lemmas, repaired statements, pure-integer deterministic convergence results, application reformulations, standing-hypothesis non-vacuity witnesses, and counterexample proofs reside in `namespace Papers.arxiv_2103_02506`. Five key compiled statements—specifically Theorem 3.1, Appendix B Lemma 6, Section 2.2 Lemma 2, Appendix A Lemma 2, and Appendix A Lemma 3—do not hold as stated even under the paper's standing assumptions and are formally refuted under standard Lean axioms in [`ConvergenceRefutation.lean`](Papers/arxiv_2103_02506/ConvergenceRefutation.lean), [`Concentration.lean`](Papers/arxiv_2103_02506/Concentration.lean), and [`Applications.lean`](Papers/arxiv_2103_02506/Applications.lean); four additional statements (Section 2.1 Lemma 1, Appendix A Lemma 1, Appendix A Proposition 1, and Appendix B Lemma 5) together with the Section 4.2 SVM subgradient are refuted in their literal formulations and formally repaired (details in [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Stochastic Cutting Planes for Data-Driven Optimization*
- **Author(s)**: Dimitris Bertsimas, Michael Lingzhi Li
- **Copyright**: Copyright © 2021 Dimitris Bertsimas, Michael Lingzhi Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02506 (`arXiv:2103.02506`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Locally Repaired Statements

The following compiled statements fail as literally printed due to missing side conditions, $\log(1/\epsilon)$ vs. $\log(2/\epsilon)$ factors, population-index typos, or sign discrepancies, and are formally refuted in their literal forms and proved in locally repaired form:

- **Section 2.1, Lemma 1 (`Stochastic_Cutting_Planes.tex:282-285`)**: literally refuted by `Papers.arxiv_2103_02506.not_lem_riskmin_literal` ($\log(1/\epsilon)$ fails for bounded convex smooth losses) and `Papers.arxiv_2103_02506.not_lem_riskmin_unbounded_constants` (no loss-independent constants $M, M'$ exist even with $\log(2/\epsilon)$); locally repaired under explicit uniform loss and gradient bounds ($|l_i| \le B$, $\|\nabla l_i\| \le B'$) with $\log(2/\epsilon)$ in `Papers.arxiv_2103_02506.riskmin_concentration_repaired` (which also preserves the Remark at `Stochastic_Cutting_Planes.tex:286-289` that convexity of the loss is unnecessary for concentration).
- **Appendix A, Lemma 1 (`Stochastic_Cutting_Planes.tex:856-863`)**: literally refuted by `Papers.arxiv_2103_02506.not_lem_matvecconcentration_literal` ($\log(1/\epsilon)$ fails as $\epsilon \to 1^-$); locally repaired with explicit finite-population bounds and $\log(2/\epsilon)$ in `Papers.arxiv_2103_02506.matvec_concentration_scalar_repaired` and `Papers.arxiv_2103_02506.matvec_concentration_vec_repaired`.
- **Appendix A, Proposition 1 (`Stochastic_Cutting_Planes.tex:871-881`)**: repairs the $1 \le i \le n$ vs. $1 \le i \le N$ population-index typo and proves Hoeffding's and Serfling's without-replacement bounds in `Papers.arxiv_2103_02506.hoeffding_withoutReplacement_serfling`, `hoeffding_withoutReplacement`, `hoeffding_withoutReplacement_min_max`, and `hoeffding_withoutReplacement_highProb`.
- **Appendix B, Lemma 5 (`Stochastic_Cutting_Planes.tex:1030-1033`)**: literally refuted for $K = 1$ (`Papers.arxiv_2103_02506.not_lem_feasibility_literal_k1`) and without `max lb` (`Papers.arxiv_2103_02506.not_lem_feasibility_literal_no_max_lb`); locally repaired for $K \ge 2$ with `max lb` in `Papers.arxiv_2103_02506.lem_feasibility_repaired`.
- **SVM subgradient (Section 4.2, Equation (8), `Stochastic_Cutting_Planes.tex:464`)**: literal `+` sign refuted in `Papers.arxiv_2103_02506.not_svm_hinge_subgradient_literal`; repaired in `Papers.arxiv_2103_02506.svmActiveSubgrad` and `Papers.arxiv_2103_02506.svm_hinge_subgradient_valid`.

## Module Overview

- [`../arxiv_2103_02506.lean`](Papers/arxiv_2103_02506/) — top-level module exporting all five submodules.
- [`Defs.lean`](Papers/arxiv_2103_02506/Defs.lean) — `DataDrivenMINLO`, feasibility/optimality predicates, Assumptions 1–3 (`AssConvexity`, `AssCompact`, `AssRandom`, and repaired `AssRandomRepaired` over `ProbabilityTheory.uniformSubsetMeasure`), cutting-plane linearizations (`objCut`, `conCut`), master/NLP specifications (`IsMasterFeasible`, `IsMasterOpt`, `IsNLPOpt`), execution traces for Algorithms 1–2 (`IsFullCuttingPlaneExec`, `IsStochasticCuttingPlaneExec`), and `etaStar`.
- [`WithoutReplacementVector.lean`](Papers/arxiv_2103_02506/WithoutReplacementVector.lean) — Hoeffding's convex-ordering theorem (Hoeffding 1963, Theorem 4) comparing sampling without replacement to i.i.d. sampling with replacement (`hoeffding_without_le_with_replacement`, derived from `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_univ`) and dimension-free norm concentration (`uniformSubsetMeasure_norm_avg_tail`, `uniformSubsetMeasure_norm_avg_le`, `uniformSubsetMeasure_norm_avg_le_of_norm_le`).
- [`Concentration.lean`](Papers/arxiv_2103_02506/Concentration.lean) — Serfling/Hoeffding without-replacement inequalities (`hoeffding_withoutReplacement_serfling`, `hoeffding_withoutReplacement`, `hoeffding_withoutReplacement_min_max`, `hoeffding_withoutReplacement_highProb`), matrix inverse perturbation (`matrix_inv_perturbation_bound`), Fréchet intersection bounds (`frechet_intersection_prob_ge`, `frechet_inter_two_ge`, `frechet_inter_four_ge`), repaired Appendix A Lemma 1 and Section 2.1 Lemma 1, and standard-Lean-axioms disproofs of the literal Section 2.1 and Appendix A statements.
- [`Applications.lean`](Papers/arxiv_2103_02506/Applications.lean) — sparse ridge regression (`sparse_reg_woodbury_identity`, `sparse_reg_quadratic_form_woodbury`, `ridge_dual_primal_eq`, `sparse_reg_ridge_reformulation`, `sparseRegGramReal_posDef`, `sparseRegDualObj_convexOn_nonneg`, `not_sparseRegDualObj_convexOn_univ`, `sparseRegMINLO`, and refutations of Section 2.2 Lemma 2), binary $\ell_2$-SVM (`svmHingeLoss`, `svmHingeLoss_eq_max`, `svmObj_eq_svmPrimalObj`, `svm_hinge_max_eq`, `svm_hinge_subgradient_valid`, `svmHingeLoss_convexOn`, `svmObj_convexOn`, and subgradient sign refutation via `Optimization.hingeLoss` and `Optimization.svmPrimalObj`), and static stochastic knapsack (`sskp_linear_reformulation_eq`, `sskp_cost_subgradient_valid`, `sskpCost_convexOn`).
- [`ConvergenceRefutation.lean`](Papers/arxiv_2103_02506/ConvergenceRefutation.lean) — repaired Appendix B Lemma 5 (`lem_feasibility_repaired`) with literal counterexamples, deterministic pure-integer cutting-plane optimality and finite convergence (`deterministic_cutting_plane_first_termination_optimal`, `deterministic_cutting_plane_pure_integer_converges`), non-vacuity witness (`standing_assumptions_nonvacuous`), and standard-Lean-axioms refutations of Theorem 3.1 and Appendix B Lemma 6.

## Source Coverage & Scope

| Compiled item (`Stochastic_Cutting_Planes.tex`) | Status | Primary Lean declaration(s) |
| :--- | :--- | :--- |
| Problem (1) (L229–233) | Formalized | `DataDrivenMINLO`, `IsFeasible`, `IsOptimalSolution` |
| Assumption 1 (L235–238) | Formalized | `AssConvexity` |
| Assumption 2 (L239–242) | Formalized | `AssCompact` |
| Assumption 3 (L243–251) | Formalized + Repaired | `AssRandom`, `AssRandomRepaired` |
| Section 2.1, Lemma 1 + Remark (L282–298) | Refuted + Repaired | `not_lem_riskmin_literal`, `not_lem_riskmin_unbounded_constants`, `riskmin_concentration_repaired` |
| Equations (3)–(4) (L307–317) | Formalized + Non-convexity witness | `sparse_reg_ridge_reformulation`, `sparseRegDualObj_convexOn_nonneg`, `not_sparseRegDualObj_convexOn_univ` |
| Section 2.2, Lemma 2 (L318–322) | Refuted | `not_lem_sparsereg_literal`, `not_lem_sparsereg_unbounded_y` |
| NLP subproblem, Algorithm 1 (L332–357) | Formalized + Pure-int conv. | `IsNLPOpt`, `IsFullCuttingPlaneExec`, `deterministic_cutting_plane_pure_integer_converges` |
| Algorithm 2 (L367–387) | Formalized | `IsStochasticCuttingPlaneExec` |
| Theorem 3.1 (L391–398) | Refuted | `not_theo_convergence_nonconvex_theta`, `not_theo_convergence_no_cq`, `not_theo_convergence_optimality_tail` |
| Equations (6)–(8), SVM subgradient (L452–472) | Formalized + Sign fixed | `svmHingeLoss_eq_max`, `svmObj_eq_svmPrimalObj`, `svm_hinge_max_eq`, `svm_hinge_subgradient_valid`, `svmObj_convexOn`, `not_svm_hinge_subgradient_literal` |
| Equations (9)–(11) (L500–518) | Formalized | `sskp_linear_reformulation_eq`, `sskp_cost_subgradient_valid`, `sskpCost_convexOn` |
| Equation (A1) (L839–841) | Formalized (transposes fixed) | `sparse_reg_woodbury_identity`, `sparse_reg_quadratic_form_woodbury` |
| Appendix A, Lemma 1 (L856–863) | Refuted + Repaired | `not_lem_matvecconcentration_literal`, `matvec_concentration_scalar_repaired`, `matvec_concentration_vec_repaired` |
| Appendix A, Proposition 1 (L871–881) | Repaired | `hoeffding_withoutReplacement`, `hoeffding_withoutReplacement_min_max`, `hoeffding_withoutReplacement_highProb` |
| Appendix A, Lemma 2 (L885–890) | Refuted | `not_lem_matrix_ineq_literal`, `not_lem_matrix_ineq_unbounded_N`, `not_lem_matrix_ineq_full_rank` |
| Appendix A, Lemma 3 (L892–903) | Refuted | `not_lem_matrix_chernoff_literal_le`, `not_lem_matrix_chernoff_literal_tail` |
| Appendix A, Lemma 4 (L944–950) | Formalized | `matrix_inv_perturbation_bound` |
| Fréchet inequality (Appendix A, L961) | Formalized | `frechet_intersection_prob_ge`, `frechet_inter_two_ge`, `frechet_inter_four_ge` |
| Appendix B, Lemma 5 (L1030–1033) | Refuted + Repaired | `not_lem_feasibility_literal_k1`, `not_lem_feasibility_literal_no_max_lb`, `lem_feasibility_repaired` |
| Appendix B, Lemma 6 (L1045–1051) | Refuted | `not_lem_lower_bound_literal` |

Expository introduction and conclusion sections (Sections 1 and 5), experimental benchmark tables (Tables 1–3), and empirical sample-size plots (Figures 1–2) are computational/descriptive and contain no additional mathematical theorems.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_02506
lake exe axioms --module Papers.arxiv_2103_02506
```

## Formalization Notes

This section records mathematical discrepancies identified when formalizing Dimitris Bertsimas and Michael Lingzhi Li, *"Stochastic Cutting Planes for Data-Driven Optimization"* (`arXiv:2103.02506v1`, 2021-03-03; compiled source `Stochastic_Cutting_Planes.tex`), together with formally verified Lean 4 counterexamples and repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2103_02506`.

The joint satisfiability of the paper's standing assumptions—convexity and differentiability (`AssConvexity`), compactness (`AssCompact` with convex `Theta`), concentration (`AssRandomRepaired`), optimal solution existence, and strict Slater feasibility—is verified on a concrete non-degenerate mixed-integer nonlinear instance (`Z = {0, 1}`, `Θ = [-1, 1]`, constraint $\theta^2 - 1/4 \le 0$, $N = 4$, $n = 2$) in `Papers.arxiv_2103_02506.standing_assumptions_nonvacuous`.

### Literal Statement Discrepancies Refuted Without Routine Local Repair

#### 1. Theorem 3.1 (`Stochastic_Cutting_Planes.tex:391-398`, `arXiv:2103.02506v1`)

**Compiled statement**: Assumes Problem (1) is feasible and attains an optimal solution $(\bm{z}^*, \bm{\theta}^*)$ under Assumptions 1–3, and asserts that Algorithm 2 terminates in finite steps $K$ with probability $1$, $\mathbb{E}[K] \le (e - 1)|\mathcal{Z}| + 1$, and $\mathbb{P}(f(\tilde{\bm{z}}^*, \tilde{\bm{\theta}}^*; [N]) \le f(\bm{z}^*, \bm{\theta}^*; [N]) + \epsilon) \ge 1 - (2K + 1)\exp(-n\epsilon^2/((2 + \sqrt{p_1 + p_2})^2 J))$ for an absolute constant $J$.

**Discrepancies and counterexamples**:
1. **Non-convex continuous feasible set $\Theta$**: Assumption 2 assumes only compactness of $\Theta \subset \mathbb{R}^{p_2}$, not convexity. With $p_1 = 0$, $p_2 = 1$, $N = 1$, $n = 1$, $m = 0$, $\mathcal{Z} = \{0\}$, $\Theta = \{0, 2\}$, $f(x) = (x - 1)^2 + x/100$, $\mathrm{lb} = -10$, and $\theta_0 = 0$, the master MILO stays at $\theta = 2$ with $\eta = -2.98$ while the NLP returns $\theta = 0$ with $f(0) = 1$, so Algorithm 2 never terminates (`Papers.arxiv_2103_02506.not_theo_convergence_nonconvex_theta`).
2. **Absence of a constraint qualification**: Even when $\Theta = [-1, 1]$ is convex and compact, Fletcher and Leyffer (1994) rely on a constraint qualification (such as Slater's condition) for outer-approximation termination when constraints are active. With $p_1 = 0$, $p_2 = 1$, $N = 1$, $m = 1$, $g_0(x) = x^2 \le 0$, $f(x) = x + 1$, $\mathrm{lb} = 0$, and $\theta_0 = 0$, the master constraint $g_0(0) + \nabla g_0(0)(\theta - 0) = 0 \le 0$ imposes no restriction on $\theta$, so the master problem repeatedly picks $\theta = -1$ with $\eta = 0$ while the NLP forces $\theta = 0$ with $f(0) = 1$, and Algorithm 2 never terminates (`Papers.arxiv_2103_02506.not_theo_convergence_no_cq`).
3. **Failure of the optimality-gap tail bound (`K = 2` pure-integer instance)**: Even on a pure-integer ($p_1 = 1$, $p_2 = 0$, $m = 0$) convex instance with $\Theta = \{0\}$ (satisfying `AssConvexity`, `AssCompact`, convex `Theta`, `AssRandom P 0 1`, `AssRandomRepaired P 0 1`, optimal solution existence, `lb = 0 ≤ f`, and feasible warm start), for any $J > 0$ we choose $n \ge 1$, $N = 10n$, $\mathcal{Z} = \{0, 4n\}$, $z_0 = 0$, and $f(S, x) = ((4n - x)/(4n))^2 + \mathbf{1}_{\{S \neq [N] \land 0 \in S\}} n^{-1}(x - x^2/(4n))$. Every valid execution terminates deterministically at $K = 2$ ($T = 1$). When $0 \in S_0$ (probability $1/10$), the sampled cut at $z_0 = 0$ has gradient $-(2n)^{-1} + n^{-1} = (2n)^{-1} > 0$, forcing the master problem to return $z_1 = 0$ with gap $f(z_1; [N]) - f(z^*; [N]) = 1 > 1/2$. Thus $\mathbb{P}(f(z_1; [N]) - f(z^*; [N]) \le 1/2) = 9/10$ for all $n \ge 1$, whereas $1 - 5\exp(-n(1/2)^2/(9J)) \to 1$ as $n \to \infty$ (`Papers.arxiv_2103_02506.not_theo_convergence_optimality_tail`).

The paper's proof of finiteness also invokes a sample-ordering symmetry argument at lines 993–996 that overlooks the conditioning event $z_{l_1} = \dots = z_{l_q}$, while Appendix B's optimality proof relies directly on Appendix B, Lemma 5 and Appendix B, Lemma 6. In the deterministic pure-integer case ($p_2 = 0$), finite convergence in at most $|\mathcal{Z}|$ steps is formally verified in `Papers.arxiv_2103_02506.deterministic_cutting_plane_pure_integer_converges`.

Downstream results not formalized (depend on Theorem 3.1): None (no subsequent compiled theorem, proposition, lemma, or corollary in `Stochastic_Cutting_Planes.tex` deduces a formal result from Theorem 3.1).

#### 2. Appendix B, Lemma 6 (`Stochastic_Cutting_Planes.tex:1045-1051`, `arXiv:2103.02506v1`)

**Compiled statement**: Asserts that for some absolute constant $D$, $\mathbb{P}(\eta^*(\bm{z}^*, \bm{\theta}^*) - f(\bm{z}^*, \bm{\theta}^*; [N]) \le \epsilon) \ge 1 - 2K \exp(-n\epsilon^2 / ((1 + \sqrt{p_1 + p_2})^2 D))$.

**Discrepancy and counterexample**: On the same $K = 2$ pure-integer convex instance above, when $0 \in S_0$ (probability $1/10$), the sampled cut at $z_0 = 0$ evaluates at $z^* = 4n$ to $3$, giving $\eta^*(z^*) - f(z^*; [N]) = 3 > 1/2$, so $\mathbb{P}(\eta^*(z^*) - f(z^*; [N]) \le 1/2) = 9/10 < 1 - 4\exp(-n(1/2)^2/(4D))$ for large $n$ and every $D > 0$ (`Papers.arxiv_2103_02506.not_lem_lower_bound_literal`). In addition, Assumption 3 bounds gradient errors without controlling the diameter $\|\bm{z}^* - \bm{z}_i\|$, which scales like $4n$ in this example.

Downstream results not formalized (depend on Appendix B, Lemma 6): Theorem 3.1 (whose optimality-gap tail bound is itself formally refuted by `Papers.arxiv_2103_02506.not_theo_convergence_optimality_tail` rather than conditionally assumed).

#### 3. Section 2.2, Lemma 2 (`Stochastic_Cutting_Planes.tex:318-322`, `arXiv:2103.02506v1`)

**Compiled statement**: Asserts that $f(\bm{z}, \bm{\theta}; [N]) = \frac{1}{N}\bm{y}^T (I_N + \gamma \sum_{i=1}^p z_i \bm{X}_i \bm{X}_i^T)^{-1} \bm{y}$ satisfies Assumption 3 unconditionally with universal constants $M, M'$ independent of $p_1, p_2, n, N$.

**Discrepancy and counterexamples**:
1. With $N = 2$, $p = 1$, $k = 1$, $n = 1$, $\gamma = 1$, $\bm{X} = 0$, and $\bm{y} = (0, 1)$, all single-sample subsets yield $|f(\bm{z}; S) - f(\bm{z}; [2])| = 1/2$, so the $\log(1/\epsilon)$ threshold in `AssRandom` drops below $1/2$ as $\epsilon \to 1^-$ and fails for every $(M, M')$ (`Papers.arxiv_2103_02506.not_lem_sparsereg_literal`).
2. Even after replacing $\log(1/\epsilon)$ by $\log(2/\epsilon)$ (`AssRandomRepaired`), taking $\bm{y} = (0, c)$ with growing $c$ makes the deviation $c^2/2$ arbitrarily large, so no $\bm{y}$-independent constants $(M, M')$ exist (`Papers.arxiv_2103_02506.not_lem_sparsereg_unbounded_y`).

Downstream results not formalized (depend on Section 2.2, Lemma 2): None (no subsequent compiled theorem, proposition, lemma, or corollary proves a formal statement from Section 2.2, Lemma 2).

#### 4. Appendix A, Lemma 2 (`Stochastic_Cutting_Planes.tex:885-890`, `arXiv:2103.02506v1`)

**Compiled statement**: Asserts $\mathbb{P}(\|(I_k/(n\gamma) + \bm{V}_S^T \bm{V}_S / n)^{-1} - (I_k/(N\gamma) + \bm{V}^T \bm{V}/N)^{-1}\| \le \sqrt{H \log(1/\epsilon)/n}) \ge 1 - \epsilon$.

**Discrepancy and counterexamples**: The regularization terms $(n\gamma)^{-1} I_k$ and $(N\gamma)^{-1} I_k$ differ deterministically rather than concentrating around a shared mean. For $\bm{V} = 0$ ($k = 1, \gamma = 1, n = 1, N = 2$), the difference of inverses equals $-I_1$ of operator norm $1$ (`Papers.arxiv_2103_02506.not_lem_matrix_ineq_literal`); for varying $N$ and $\bm{V} = 0$, the norm is $N - 1$ (`Papers.arxiv_2103_02506.not_lem_matrix_ineq_unbounded_N`). Even for full-column-rank matrices $\bm{V} \in \mathbb{R}^{N \times 1}$ with $V_{i,0} = N^{-1}$ (satisfying $\bm{V}^T\bm{V} \neq 0$, $\bm{V}^T\bm{V} \succ 0$, and $|V_{i,0}| \le 1$), the exact difference has norm $\frac{N^2}{N+1} - \frac{N^2}{N^2+1} \ge \frac{N}{2} - 1$, refuting any $N$-independent constant $H$ even with $\log(2/\epsilon)$ (`Papers.arxiv_2103_02506.not_lem_matrix_ineq_full_rank`). Notice also that Equation (A1) in Appendix A uses $\frac{I_k}{\gamma} + \bm{V}^T \bm{V}$ (not $\frac{I_k}{N\gamma} + \frac{\bm{V}^T\bm{V}}{N}$), which would require dividing by $N$ vs. $n$ differently in line 851.

Downstream results not formalized (depend on Appendix A, Lemma 2): Section 2.2, Lemma 2 (itself formally refuted by `Papers.arxiv_2103_02506.not_lem_sparsereg_literal` and `Papers.arxiv_2103_02506.not_lem_sparsereg_unbounded_y`).

#### 5. Appendix A, Lemma 3 (`Stochastic_Cutting_Planes.tex:892-903`, `arXiv:2103.02506v1`)

**Compiled statement**: States the upper-tail Matrix Chernoff bound with `≤ (1 + δ) μ_max` and right-hand side $k \exp(-\delta^2 \mu_{\max}/(4D))$ for all $\delta \ge 0$.

**Discrepancies and counterexamples**:
1. Line 901 prints `\leq (1+\delta)\mu_{\max}` instead of `\geq`; at $N = 1$, $\ell = 1$, $k = 1$, $X_0 = 1$, $D = 1$, $\delta = 3$, the literal probability is $1 > \exp(-9/4)$ (`Papers.arxiv_2103_02506.not_lem_matrix_chernoff_literal_le`).
2. Even after correcting `≤` to `≥`, the quadratic exponent $-\delta^2 \mu_{\max}/(4D)$ does not hold for all $\delta \ge 0$ (in Tropp 2012, Theorem 1.1 / Section 2.2, the quadratic bound holds for bounded $\delta$, while the general bound decays like $(e^\delta / (1+\delta)^{1+\delta})^{\mu_{\max}/D}$, linear in $\delta \log \delta$ for large $\delta$). At $N = 100$, $\ell = 2$, $k = 1$, $D = 1$, $\delta = 49$ with $X_0 = X_1 = I_1$ and $X_i = 0$ for $i \ge 2$ ($\mu_{\max} = 1/25$), sampling $\{0, 1\}$ has probability $1/4950 > \exp(-2401/100)$ (`Papers.arxiv_2103_02506.not_lem_matrix_chernoff_literal_tail`).

Downstream results not formalized (depend on Appendix A, Lemma 3): Appendix A, Lemma 2 and Section 2.2, Lemma 2 (both formally refuted above).

---

### Locally Repaired Statements and Typographical Notes

- **Section 2.1, Lemma 1 (`Stochastic_Cutting_Planes.tex:282-285`)**: Claims that for every once-differentiable loss $l$, the empirical risk $f(\bm{z}, \bm{\theta}; [N]) = \frac{1}{N} \sum_{i=1}^N l(\bm{y}_i, \bm{x}_i, \bm{z}, \bm{\theta})$ satisfies Assumption 3 with universal constants $M, M'$. Even on a fixed bounded convex smooth loss ($l_0 = 0$, $l_1 = 1$, $N = 2$, $n = 1$), `AssRandom P M M'` fails as $\epsilon \to 1^-$ for every $(M, M')$ (`Papers.arxiv_2103_02506.not_lem_riskmin_literal`), and even under `AssRandomRepaired` ($\log(2/\epsilon)$), no universal loss-independent constants $M, M'$ exist across all differentiable convex losses (`Papers.arxiv_2103_02506.not_lem_riskmin_unbounded_constants`). Under explicit uniform loss and gradient bounds $|l_i| \le B$ and $\|\nabla l_i\| \le B'$ over $\mathcal{Z} \times \Theta$, concentration with $\log(2/\epsilon)$ holds without assuming convexity of $l$ (`Papers.arxiv_2103_02506.riskmin_concentration_repaired`), matching the Remark at lines 286–289. (Sections 4.2 and 4.3 at lines 460 and 508 remark in prose that SVM hinge loss and SSKP satisfy Assumption 3 via Section 2.1 Lemma 1, which requires explicit uniform boundedness assumptions per `riskmin_concentration_repaired`.)
- **Appendix A, Lemma 1 (`Stochastic_Cutting_Planes.tex:856-863`)**: Uses $\log(1/\epsilon)$ instead of $\log(2/\epsilon)$ and omits finite-population bounds on $\bm{y}$ and $\bm{v}$. At $N = 2$, $n = 1$, $k = 1$, $\bm{y} = (0, 1)$, and $\bm{v}_i = (y_i)$, both literal inequalities fail for every $A, B \in \mathbb{R}$ as $\epsilon \to 1^-$ (`Papers.arxiv_2103_02506.not_lem_matvecconcentration_literal`). Adding explicit uniform bounds and $\log(2/\epsilon)$ yields the locally repaired bounds `Papers.arxiv_2103_02506.matvec_concentration_scalar_repaired` and `Papers.arxiv_2103_02506.matvec_concentration_vec_repaired`.
- **Assumption 3 (`Stochastic_Cutting_Planes.tex:243-251`)**: Uses $\log(1/\epsilon)$, which vanishes at $\epsilon = 1$ and contradicts any non-constant empirical mean as $\epsilon \to 1^-$. Formalized both literally (`AssRandom`) and repaired with $\log(2/\epsilon)$ (`AssRandomRepaired`).
- **Appendix A, Proposition 1 (`Stochastic_Cutting_Planes.tex:871-881`)**: Line 873 prints `\mathcal{X}=(x_1,\ldots,x_n)` for a population of size $N$, and line 875 prints $\min_{1\le i\le n} x_i$ and $\max_{1\le i\le n} x_i$ instead of $1 \le i \le N$. Repaired using Serfling's inequality (`ProbabilityTheory.powersetCard_serfling_tail` and Boucheron–Lugosi–Massart 2013) in `hoeffding_withoutReplacement`, `hoeffding_withoutReplacement_min_max`, and `hoeffding_withoutReplacement_highProb`.
- **Appendix B, Lemma 5 (`Stochastic_Cutting_Planes.tex:1030-1033`)**: States $\eta^*(\bm{z}^*, \bm{\theta}^*) \ge f(\tilde{\bm{z}}^*, \tilde{\bm{\theta}}^*; S_K^n)$ without assuming $K \ge 2$ ($T \ge 1$) or taking $\max(\mathrm{lb}, \eta^*)$. Both omissions admit literal counterexamples (`not_lem_feasibility_literal_k1`, `not_lem_feasibility_literal_no_max_lb`); repaired with $1 \le T$ and `max lb` in `lem_feasibility_repaired`.
- **Sparse regression convexity domain (Equation (4), `Stochastic_Cutting_Planes.tex:317`)**: Claims Equation (4) is globally convex in $\bm{z}$, whereas $I_N + \gamma \sum_{i=1}^p z_i \bm{X}_i \bm{X}_i^T$ can become singular for negative $z_i$ and fails Jensen's inequality at nonsingular negative points; singularity at $z_0 = -1$ and non-convexity on `Set.univ` are witnessed in `not_sparseRegDualObj_convexOn_univ`, while positive definiteness and convexity on the nonnegative orthant $\{z \mid \forall i, 0 \le z_i\}$ are proved in `sparseRegGramReal_posDef` and `sparseRegDualObj_convexOn_nonneg`.
- **Woodbury identity transposes (Equation (A1), `Stochastic_Cutting_Planes.tex:840`)**: Omits the transpose on the rightmost $\bm{X}_{\bm{z}}$ and $\bm{V}$ factors in line 840 (note that for $\bm{V} \in \mathbb{R}^{N \times k}$, $\bm{V}(\cdot)\bm{V}\bm{y}$ is dimensionally incompatible when $k \neq N$). Formalized with the proper transpose $\bm{V}^T$ in `sparse_reg_woodbury_identity` and `sparse_reg_quadratic_form_woodbury`.
- **SVM subgradient sign (Equations (6)–(8), `Stochastic_Cutting_Planes.tex:458, 464`)**: Line 458 writes $\bm{w}$ for $\bm{\theta}$, and line 464 states $\partial R(\bm{\theta}) = \frac{1}{N}\sum_{i=1}^N c_i y_i \bm{x}_i$ with a missing minus sign. The positive-sign formula fails the convex subgradient inequality even for $N = d = 1$ (`not_svm_hinge_subgradient_literal`); the corrected subgradient $-\frac{1}{N}\sum_{i=1}^N c_i y_i \bm{x}_i$ (`svmActiveSubgrad`) is verified globally valid in `svm_hinge_subgradient_valid`.
- **SSKP linear reformulation notation (Equations (10)–(11), `Stochastic_Cutting_Planes.tex:514-518`)**: Line 514 writes $\bm{x} \in \mathbb{R}^n$ for $\mathbb{R}^N$, and line 516 writes $\sum_{j=1}^N z_j$ in Equation (10) instead of $\sum_{j=1}^N x_j$ matching Equation (11). Formalized with auxiliary variables $x \in \mathbb{R}^N$ in `sskpLinearObj` and `sskp_linear_reformulation_eq`.
