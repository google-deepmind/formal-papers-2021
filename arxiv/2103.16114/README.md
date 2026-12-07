# Variational Approach to Perturbed Non-Instantaneous Impulsive Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Variational approach to the existence of solutions for non-instantaneous impulsive differential equations with perturbation* (`arXiv:2103.16114v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Variational approach to the existence of solutions for non-instantaneous impulsive differential equations with perturbation*
- **Author(s)**: Wangjin Yao, Liping Dong, Jing Zeng
- **Copyright**: Copyright © 2021 Wangjin Yao, Liping Dong, Jing Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16114 (`arXiv:2103.16114v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminaries, lemmas, and main existence results in `main.tex` (`arXiv:2103.16114v1`) under standard Lean axioms:

- **Boundary value problem & classical-to-weak formulation** (`(1.1)`, `(2.4)`): piecewise-$C^2$/$C^1$ classical solutions on the partition $0 = s_0 < t_1 < s_1 < \dots < t_N < s_N < t_{N+1} = T$ with prescribed impulse slopes $u'(t) = \alpha_i$ on $(t_i, s_i]$ and $L^2(0, T)$ perturbation $p$, weak solutions in the homogeneous Dirichlet Sobolev space $W_0^{1,2}(0, T)$, and subinterval integration by parts proving every classical solution is a weak solution.
- **Dirichlet eigenvalue problem & Sobolev estimates** (`(1.3)`, `(2.1)`): weak and classical formulations of $-u'' = \lambda u$ with $u(0) = u(T) = 0$, identification of the principal eigenvalue $\lambda_1 = (\pi / T)^2$, sharp 1D Poincaré inequalities, supremum embedding $\|u\|_\infty \le \beta \|u'\|_{L^2}$ with $\beta = (T\lambda_1)^{-1/2} + T^{1/2} = \sqrt{T}(\pi^{-1} + 1)$, and impulse/perturbation estimates.
- **Variational energy functional & $C^1$ calculus** (`(2.5)`, `(2.7)`): Carathéodory-$C^1$ Nemytskii functional calculus under `(H1)`, $C^1$ Fréchet differentiability of the energy functional $I$ on $D_0^{1,2}(0, T)$, and equivalence between critical points of $I$ and weak solutions of `(1.1)`.
- **Ambrosetti–Rabinowitz growth bounds & Palais–Smale compactness** (Lemma 2.3, Lemma 2.5): sub- and super-quadratic bounds under `(H1)` and `(H2)`, and Palais–Smale compactness of $I$ via Rellich weak-to-uniform compactness on $D_0^{1,2}(0, T) \hookrightarrow C([0, T])$.
- **Mountain pass existence theorem & joint non-vacuity** (Theorem 1.2): existence of a nontrivial critical point $g \in D_0^{1,2}(0, T)$ with $I(g) \ge \alpha > 0$ and a nontrivial weak solution $u \in W_0^{1,2}(0, T)$ under `(H1)`–`(H3)`, accompanied by an explicit non-degenerate witness on $[0, 1]$ where all hypotheses hold jointly and $u = 0$ is not a solution.

Three minor statement discrepancies in `arXiv:2103.16114v1` (the $L^1$ integrability hypothesis in Lemma 2.3, the impulse-sum sign in display `(2.7)`, and the path-domain typo in Theorem 2.2) are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`(H1)`, `(H2)`), Section 2 (Lemma 2.3) | `Papers.arxiv_2103_16114.NonlinearGrowth` | `IsImpulsivePartition`, `IsCaratheodoryC1`, `AssumptionH1`, `AssumptionH2`, `contDiff_integral_caratheodory`, `ambrosetti_rabinowitz_pointwise_bounds`, `lemma_2_3_growth_bounds` |
| Section 1 (`(1.3)`, `(H3)`), Section 2 (Definition 2.1, Theorem 2.2, `(2.1)`) | `Papers.arxiv_2103_16114.Preliminaries` | `IsBoundedPalaisSmale`, `mountain_pass_theorem`, `isLeast_dirichletEigenvalue`, `poincare_inequality_w1p0`, `embeddingConst`, `perturbationThreshold`, `AssumptionH3` |
| Section 1 (`(1.1)`), Section 2 (`(2.4)`, `(2.5)`, `(2.7)`) | `Papers.arxiv_2103_16114.VariationalFunctional` | `IsClassicalImpulsiveSolution`, `IsWeakSolution`, `isWeakSolution_classicalToW1p0`, `energyFunctional`, `contDiff_energyFunctional`, `fderiv_energyFunctional_apply`, `isWeakSolution_iff_fderiv_energyFunctional_eq_zero` |
| Section 1 (Theorem 1.2), Section 2 (Lemma 2.5), Section 3 | `Papers.arxiv_2103_16114.Existence` | `palais_smale_energyFunctional`, `energyFunctional_ge_on_sphere`, `exists_energyFunctional_valley_le_zero`, `theorem_1_2_exists_weak_solution`, `exists_joint_H1_H2_H3_nontrivial_witness` |

## Formalization Notes

This note records three statement discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2103.16114v1`) together with compiling Lean 4 counterexamples and sharp statements.

### 1. Missing $L^1$ Domination Hypothesis `(H1)` in Lemma 2.3 (lines 358–365)

- **Source statement**: Lemma 2.3 (`main.tex`, lines 358–365 of `arXiv:2103.16114v1`) assumes only `(H2)` (alongside the standing Carathéodory-$C^1$ regularity on $(s_i, t_{i+1}]$) and asserts that there exist functions $M_i, m_i, b_i \in L^1(s_i, t_{i+1})$ that are almost everywhere positive and satisfy $F_i(t, x) \le M_i(t)|x|^{\mu_i}$ for $|x| \le 1$ and $F_i(t, x) \ge m_i(t)|x|^{\mu_i} - b_i(t)$ for $x \in \mathbb{R}$, where $m_i(t) := \min_{|x|=1} F_i(t, x)$ and $M_i(t) := \max_{|x|=1} F_i(t, x)$.
- **Discrepancy**: While the pointwise positivity $0 < m_i(t) \le M_i(t)$ and the sub- and super-quadratic inequalities with $b_i(t) = m_i(t)$ hold almost everywhere under the standing Carathéodory-$C^1$ condition and `(H2)` alone, condition `(H2)` imposes no upper bound on the $t$-dependence of $F_i(t, \pm 1)$ and therefore does not imply $M_i, m_i \in L^1(s_i, t_{i+1})$. Adding `(H1)` (which is already assumed in Lemma 2.5 and Theorem 1.2) supplies the $L^1$ domination $|F_i(t, \pm 1)| \le \alpha(1) b(t) \in L^1(s_i, t_{i+1})$.
- **Counterexample (`erratum_le2_not_integrableOn_without_assumptionH1` in `Papers.arxiv_2103_16114.NonlinearGrowth`)**: Take $N = 1$, $T = 1$, $s_0 = 0 < t_1 = 1/3 < s_1 = 2/3 < t_2 = 1$, $\mu_i = 3$, and $F_i(t, x) = (t - s_i)^{-1} x^4$ for $t > s_i$ (and $0$ otherwise). Then $F_i$ satisfies the impulsive partition conditions, Carathéodory-$C^1$ regularity, and `(H2)`, while $m_0(t) = M_0(t) = t^{-1} \notin L^1(0, 1/3]$.
- **Repaired statements**: `ambrosetti_rabinowitz_pointwise_bounds` establishes all almost-everywhere positivity and growth inequalities under standing Carathéodory-$C^1$ regularity and `(H2)` alone, and `lemma_2_3_growth_bounds` adds `(H1)` to conclude $M_i, m_i, b_i \in L^1(s_i, t_{i+1}]$.

### 2. Impulse-Sum Sign in Display `(2.7)` (lines 350–355)

- **Source statement**: Display `(2.7)` (`main.tex`, lines 350–355 of `arXiv:2103.16114v1`) writes the Fréchet derivative of the variational functional `(2.5)` (lines 313–318) as
  $$I'(u)v = \int_0^T u' v'\,dt + \sum_{i=1}^N [\alpha_{i-1} - \alpha_i] v(t_i) - \sum_{i=0}^N \int_{s_i}^{t_{i+1}} \bigl(D_x F_i(t, u(t) - u(t_{i+1})) + p(t)\bigr)(v(t) - v(t_{i+1}))\,dt.$$
- **Discrepancy**: In `(2.5)` (line 315), the linear impulse contribution to $I(u)$ carries a minus sign, $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) u(t_i)$. Differentiating $I$ with respect to $u$ in direction $v$ therefore yields $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) v(t_i)$ rather than $+\sum_{i=1}^N [\alpha_{i-1} - \alpha_i] v(t_i)$. With this minus sign, the critical-point condition $I'(u)v = 0$ matches the weak formulation `(2.4)` (lines 303–308).
- **Counterexample (`erratum_eq12_sign_counterexample` in `Papers.arxiv_2103_16114.VariationalFunctional`)**: Take $N = 1$, $T = 1$, $s_0 = 0 < t_1 = 1/4 < s_1 = 1/2 < t_2 = 1$, $\alpha_0 = 1$, $\alpha_1 = 0$, $F = 0$, $p = 0$, $u = 0$, and $v \in D_0^{1,2}(0, 1)$ with continuous representative $v(t) = \sin(\pi t)$. All standing hypotheses and `(H1)` hold, the true Fréchet derivative is $I'(0)v = -v(1/4) = -\sqrt{2}/2$, and the printed formula in `(2.7)` evaluates to $+v(1/4) = +\sqrt{2}/2 \ne I'(0)v$.
- **Repaired statements**: `fderiv_energyFunctional_apply` proves the exact derivative formula with $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) v(t_i)$, and `isWeakSolution_iff_fderiv_energyFunctional_eq_zero` proves the equivalence between critical points of $I$ and weak solutions of `(1.1)`.

### 3. Path-Domain Typo in Theorem 2.2 (line 257)

- **Source statement**: Theorem 2.2 (`main.tex`, lines 250–258 of `arXiv:2103.16114v1`) characterizes the minimax critical value of a $C^1$ functional $I : E \to \mathbb{R}$ on an arbitrary real Banach space $E$ as $c = \inf_{g \in \Gamma} \max_{s \in [0, 1]} I(g(s))$, where line 257 prints $\Gamma = \{g \in C([0, T], E) \mid g(0) = 0,\, g(1) = e\}$.
- **Discrepancy**: The symbol $T$ is unbound in the abstract Banach-space statement of Theorem 2.2, whereas line 256 takes $\max_{s \in [0, 1]} I(g(s))$, the endpoint condition evaluates $g(1) = e$, and the cited source (Rabinowitz, 1986, Theorem 2.2) uses $C([0, 1], E)$. Thus $C([0, T], E)$ is a typographical slip for $C([0, 1], E)$.
- **Repaired statement**: `mountain_pass_theorem` (in `Papers.arxiv_2103_16114.Preliminaries`) takes the minimax value `TauCeti.originMountainPassLevel I e` over the unit-interval path family `TauCeti.originMountainPassPaths e` ($g \in C([0, 1], E)$ with $g(0) = 0$ and $g(1) = e$).
