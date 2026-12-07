# Global Behavior of Positive Solutions of a Third-Order Difference Equations System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source (`Phonghptspht08_8_2021.tex`) of Mai Nam Phong, *Global behavior of positive solutions of a third order difference equations system* (`arXiv:2108.05534v1`), together with compiling Lean counterexamples and the sharp amended statements formalized in `Papers/arxiv_2108_05534/`.

---

### 1. Index Shift in the Comparison Recurrence of Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 and its proof, Eq. (3.7)–(3.12) (lines 304–322 and 363–393 of `Phonghptspht08_8_2021.tex` in `arXiv:2108.05534v1`).
- **Note**: The comparison sequences $(s_n, t_n)$ in Eq. (3.3)–(3.4) are initialized by $s_i = x_i$ and $t_i = y_i$ for $i = 1, 2, 3$ and defined recursively by $s_n = \alpha + \alpha^{-p} t_{n-1}$ and $t_n = \alpha + \alpha^{-q} s_{n-1}$ for $n \ge 4$. Equations (3.7)–(3.8) state $s_{n+2} = a s_n + b$ for $n \ge 2$ and apply it starting at $n = 2$ to deduce
  $$
  x_{2n+2} < s_{2n+2} = x_2 a^n + \frac{b}{1 - a}(1 - a^n), \qquad n = 0, 1, 2, \dots
  $$
  in Eq. (3.11) (and analogously for $y_{2n+2}$ in Eq. (3.12)). While Eq. (3.11) holds at $n = 0$ ($x_2 = s_2$), because $s_4 = \alpha + \alpha^{-p} y_3$ depends on $y_3 = \alpha + (x_2 / x_0)^q$ rather than $x_2$, the two-step affine recurrence $s_{n+2} = a s_n + b$ holds for $n \ge 3$ rather than $n = 2$ and Eq. (3.11) fails for $n \ge 1$. Consequently, the closed form on even indices starts at $2n + 4$ ($n \ge 0$) with initial value $s_4 = \alpha + \alpha^{-p} y_3$.
- **Compiling counterexample**: `Papers.arxiv_2108_05534.theorem_3_1_even_bound_counterexample` in `Papers/arxiv_2108_05534/Boundedness.lean` constructs the positive solution with $\alpha = 2$, $p = 1$, $q = 1$, and initial values $(x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0) = (2, 2, 1/100, 2, 2, 2)$. At $n = 1$ ($2n + 2 = 4$), $x_4 = 61252 / 401 > 152$, whereas the formula $x_2 a^1 + \frac{b}{1 - a}(1 - a^1)$ evaluates to $6001 / 1600 < 4$.
- **Amended formalization**: `Papers.arxiv_2108_05534.theorem_3_1_boundedness_and_persistence` and `Papers.arxiv_2108_05534.positive_solution_bddAbove_and_persists` in `Papers/arxiv_2108_05534/Boundedness.lean` establish the shifted geometric upper bounds on $x_{2n+4}, y_{2n+4}$ (initialized at $s_4 = \alpha + \alpha^{-p} y_3$, $t_4 = \alpha + \alpha^{-q} x_3$) and $x_{2n+3}, y_{2n+3}$ for all $n \ge 0$, from which uniform persistence $\alpha < x_n \le M_x$ and $\alpha < y_n \le M_y$ for all $n \ge 1$ follows intact.

---

### 2. Non-Triviality Hypothesis, Root/Ratio Disjunction, and Remainder Terms in Theorem 5.2

- **Source location**: Section 5, Theorem 5.2 and its proof, including Eq. (5.4) (lines 566–621 of `Phonghptspht08_8_2021.tex` in `arXiv:2108.05534v1`).
- **Note**:
  1. *Omitted non-triviality hypothesis*: The compiled statement of Theorem 5.2 (lines 566–597 of `Phonghptspht08_8_2021.tex`) applies to every solution $\{(x_n, y_n)\}$ converging to $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$ without excluding solutions that are eventually equal to the equilibrium. For the constant equilibrium solution $x_n = y_n = \alpha + 1$ ($\alpha, p, q > 0$), $\mathbf{e}_n = 0$ for all $n \ge 0$, so $\lim_{n\to\infty} \sqrt[n]{\|\mathbf{e}_n\|} = 0$, whereas every eigenvalue $\lambda$ of $J_F(\bar{x}, \bar{y})$ satisfies $\lambda^6 = \frac{pq}{(\alpha + 1)^2}(\lambda^2 - 1)^2$ and hence $\lambda \ne 0$.
  2. *Conjunction instead of disjunction and failure of the ratio limit*: Theorem 5.2 concludes that **both** $\lim_{n\to\infty} \sqrt[n]{\|\mathbf{e}_n\|}$ and $\lim_{n\to\infty} \|\mathbf{e}_{n+1}\| / \|\mathbf{e}_n\|$ exist and equal the modulus of an eigenvalue of $J_F(\bar{x}, \bar{y})$. In fact, the consecutive ratio limit $\lim_{n\to\infty} \|\mathbf{e}_{n+1}\| / \|\mathbf{e}_n\|$ does not generally converge—as illustrated when the dominant eigenvalues of $J_F(\bar{x}, \bar{y})$ form a complex-conjugate pair, such as in Example 6.1—and Perron's theorem (Theorem 5.1) establishes only the disjunction (and the $n$-th root limit $\lim_{n\to\infty} \sqrt[n]{\|\mathbf{e}_n\|}$) when $\mathbf{e}_n$ is not eventually zero.
  3. *First-order Taylor remainder in Eq. (5.4)*: Lines 600–621 write exact equality for $x_{n+1} - \bar{x}$ and $y_{n+1} - \bar{y}$ using the first-order partial derivatives $b_0 = p y_n^{p-1}/y_{n-2}^p$, $b_2 = -p y_n^p/y_{n-2}^{p+1}$, $c_0 = q x_n^{q-1}/x_{n-2}^q$, $c_2 = -q x_n^q/x_{n-2}^{q+1}$, which holds up to higher-order remainder terms.
- **Compiling counterexample**: `Papers.arxiv_2108_05534.counterexample_theorem_5_2_equilibrium` in `Papers/arxiv_2108_05534/Examples.lean` (using `Papers.arxiv_2108_05534.eigenvalue_jacobianAtEquilibrium_ne_zero` in `Papers/arxiv_2108_05534/RateOfConvergence.lean`) exhibits the constant equilibrium solution $x_n = y_n = \alpha + 1$ for any $\alpha, p, q > 0$, showing $\mathbf{e}_n = 0$ for all $n \ge 0$ while every eigenvalue $\lambda$ of $J_F(\alpha + 1, \alpha + 1)$ is nonzero.
- **Amended formalization**: `Papers.arxiv_2108_05534.theorem_5_2_rate_of_convergence` in `Papers/arxiv_2108_05534/RateOfConvergence.lean` assumes that $\mathbf{e}_n$ is not eventually zero (`¬ ∀ᶠ n in atTop, errorVec α x y n = 0`) and proves that $\lim_{n\to\infty} \|\mathbf{e}_n\|^{1/n} = |\lambda|$ for an eigenvalue $\lambda$ of $J_F(\bar{x}, \bar{y})$, using the exact mean-value finite-difference matrix decomposition `errorVec_recurrence` (whose entries converge to the exact same Jacobian limits $p/(\alpha + 1)$ and $q/(\alpha + 1)$ in `tendsto_perturbationMatrix_zero`) together with `Dynamics.perron_asymptotic_rate_real_of_tendsto_zero`.

## Source & Attribution

- **Title**: *Global behavior of positive solutions of a third order difference equations system*
- **Author(s)**: Mai Nam Phong
- **Copyright**: Copyright © 2021 Mai Nam Phong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05534 (`arXiv:2108.05534`, version `arXiv:2108.05534v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, and examples in Sections 1–6 of Mai Nam Phong, *Global behavior of positive solutions of a third order difference equations system* (`arXiv:2108.05534v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

$$
x_{n+1} = \alpha + \frac{y_n^p}{y_{n-2}^p}, \qquad
y_{n+1} = \alpha + \frac{x_n^q}{x_{n-2}^q}, \qquad n = 0, 1, 2, \dots,
$$

with parameters $\alpha, p, q > 0$ and positive initial conditions $x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0 \in (0, \infty)$.

All definitions and theorems are stated on canonical discrete-time dynamical systems carriers (`Dynamics.IsDiscreteLyapunovStable`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`, `Matrix.IsSchurStable`, and `Dynamics.perron_asymptotic_rate_of_tendsto_zero`) across the split modules under `Papers/arxiv_2108_05534/*.lean` inside `namespace Papers.arxiv_2108_05534`. Two minor mathematical discrepancies in Sections 3 and 5 of `arXiv:2108.05534v1` are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | System Eq. (1.1), Eq. (1.2)–(1.4), Definition 1.1–1.4 | `Papers/arxiv_2108_05534/Defs.lean` | `IsGeneralSystemSolution`, `IsEquilibriumPoint`, `IsPositiveSolution`, `unique_positive_equilibrium`, `solX`, `solY`, `IsPosSemiCycle`, `IsNegSemiCycle`, `OscillatesAbout`, `stateStepMap`, `equilibriumVec`, `positiveStateSet`, `jacobianAtEquilibrium` |
| Section 2 | Lemma 2.1 | `Papers/arxiv_2108_05534/SemiCycle.lean` | `pos_semiCycle_ge_three_of_prev_neg`, `neg_semiCycle_ge_three_of_prev_pos`, `lemma_2_1_semiCycle_trichotomy` |
| Section 2 | Lemma 2.2 | `Papers/arxiv_2108_05534/SemiCycle.lean` | `lemma_2_2_no_nontrivial_two_periodic` |
| Section 2 | Lemma 2.3 | `Papers/arxiv_2108_05534/SemiCycle.lean` | `lemma_2_3a_increasing_nonoscillatory` |
| Section 2 | Lemma 2.4 | `Papers/arxiv_2108_05534/SemiCycle.lean` | `lemma_2_3b_no_infinite_neg_semiCycle` |
| Section 2 | Lemma 2.5 | `Papers/arxiv_2108_05534/SemiCycle.lean` | `lemma_2_4_no_decreasing_nonoscillatory` |
| Section 3 | Theorem 3.1, Eq. (3.1)–(3.12) | `Papers/arxiv_2108_05534/Boundedness.lean` | `compS`, `compT`, `sol_lt_comp`, `compS_add_two`, `compT_add_two`, `theorem_3_1_boundedness_and_persistence`, `positive_solution_bddAbove_and_persists`, `theorem_3_1_even_bound_counterexample` |
| Section 4 | Theorem 4.1 | `Papers/arxiv_2108_05534/GlobalStability.lean` | `theorem_4_1_global_attractor` |
| Section 4 | Theorem 4.2 | `Papers/arxiv_2108_05534/GlobalStability.lean` | `diagSimilarJacobian`, `jacobianAtEquilibrium_eigenvalue_norm_lt_one`, `jacobianAtEquilibrium_isSchurStable`, `hasFDerivAt_stateStepMap_equilibriumVec`, `theorem_4_2_locally_asymptotically_stable` |
| Section 4 | Theorem 4.3 | `Papers/arxiv_2108_05534/GlobalStability.lean` | `theorem_4_3_globally_asymptotically_stable` |
| Section 5 | Theorem 5.1 | `Papers/arxiv_2108_05534/RateOfConvergence.lean` | `theorem_5_1_perron` (instantiating `Dynamics.perron_asymptotic_rate_or_ratio_of_tendsto_zero`) |
| Section 5 | Theorem 5.2, Eq. (5.4) | `Papers/arxiv_2108_05534/RateOfConvergence.lean` | `errorVec`, `perturbationMatrix`, `errorVec_recurrence`, `tendsto_perturbationMatrix_zero`, `theorem_5_2_rate_of_convergence`, `eigenvalue_jacobianAtEquilibrium_spec`, `eigenvalue_jacobianAtEquilibrium_ne_zero` |
| Section 6 | Example 6.1–6.4 | `Papers/arxiv_2108_05534/Examples.lean` | `example_6_1_globally_asymptotically_stable`, `example_6_1_solution_converges`, `example_6_2_globally_asymptotically_stable`, `example_6_2_solution_converges`, `example_6_3_not_globally_asymptotically_stable`, `example_6_4_not_globally_asymptotically_stable`, `counterexample_theorem_5_2_equilibrium` |
