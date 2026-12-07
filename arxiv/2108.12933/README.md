# Analyticity of $\mathrm{WLUD}^\infty$ Functions of One and Several Variables in a Complete Non-Archimedean Valued Field

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Nondegeneracy Hypothesis in One-Variable Taylor's Theorem with Remainder

- **Source location**: Section 2, Taylor's Theorem with Remainder (``, lines 191–200 of `main.tex`, `arXiv:2108.12933v2`).
- **Note**: The compiled statement reads:
  > Let $A \subseteq \mathcal{N}$ be open, let $k \in \mathbb{N}$ be given, and let $f : A \to \mathcal{N}$ be $\mathrm{WLUD}^{k+2}$ on $A$. Assume further that $f^{(j)}$ is $\mathrm{WLUD}^2$ on $A$ for $0 \le j \le k$. Then, for every $x \in A$, there exists a neighborhood $U$ of $x$ in $A$ such that, for any $y \in U$, there exists $c \in [\min(y, x), \max(y, x)]$ such that
  > $$f(y) = \sum_{j=0}^k \frac{f^{(j)}(x)}{j!}(y - x)^j + \frac{f^{(k+1)}(c)}{(k+1)!}(y - x)^{k+1}.$$

  Because the proof applies the Local Mean Value Theorem (``, lines 163–169, which requires $g''(x_0) \neq 0$) iteratively to the remainder derivatives up to $f^{(k)}$, the nondegeneracy condition $f^{(k+2)}(x) \neq 0$ at the expansion point $x \in A$ is needed for the Lagrange remainder formula to hold. Without $f^{(k+2)}(x) \neq 0$, a locally constant non-zero function whose derivatives vanish identically satisfies all hypotheses of `` while failing the conclusion on every neighborhood of $x$.
- **Formalized Counterexample**: Over any non-Archimedean linearly ordered field $\mathcal{N}$ with Archimedean skeleton group in its order topology (and concretely on the canonical real-closed Hahn series field $\mathbb{R}\llbracket \mathbb{Q} \rrbracket = \mathrm{Lex}(\mathrm{HahnSeries}\ \mathbb{Q}\ \mathbb{R})$), fix a positive infinitesimal $d > 0$ ($\lambda(d) > 0$) and define $f : \mathcal{N} \to \mathcal{N}$ by $f(t) = d^{n^2}$ on each pairwise disjoint clopen valuation ball $C_n = \{t \in \mathcal{N} \mid \lambda(d^n) < \lambda(t - d^n)\}$ ($n \ge 1$) and $f(t) = 0$ outside $\bigcup_{n \ge 1} C_n$. All iterated derivatives $f^{(j)}$ ($j \ge 1$) vanish identically on $\mathcal{N}$ and $f \in \mathrm{WLUD}^\infty(\mathcal{N})$, yet every neighborhood $U$ of $0$ contains $y = d^n$ for sufficiently large $n \ge 1$, where $f(d^n) = d^{n^2} > 0$ while the right-hand side evaluates to $0$ for every $c \in \mathcal{N}$. See:
  - `Papers.arxiv_2108_12933.Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder` (`OneVariableTaylorErratum.lean`)
  - `Papers.arxiv_2108_12933.Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder_lex_hahnSeries` (`OneVariableTaylorErratum.lean`)
- **Formalized statement**: Adding the nondegeneracy hypothesis $f^{(k+2)}(x) \neq 0$ at $x \in A$ makes the proof via the Local Mean Value Theorem go through as intended; see `Papers.arxiv_2108_12933.Nonarchimedean.taylor_theorem_with_remainder` in [`OneVariableCalculus.lean`](Papers/arxiv_2108_12933/OneVariableCalculus.lean).

## Source & Attribution

- **Title**: *On the analyticity of WLUD$^\infty$ functions of one variable and WLUD$^\infty$ functions of several variables in a complete non-Archimedean valued field*
- **Author(s)**: Khodr Shamseddine
- **Copyright**: Copyright © 2021 Khodr Shamseddine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12933 (`arXiv:2108.12933v2`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, and theorems of Khodr Shamseddine's paper `arXiv:2108.12933v2` over a complete real-closed non-Archimedean ordered field extension $\mathcal{N}$ of $\mathbb{R}$ whose Hahn skeleton group $S_{\mathcal{N}}$ is Archimedean, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All project declarations are isolated inside `namespace Papers.arxiv_2108_12933`.

Specifically, the formalization includes:
- **Section 1 (Hahn Valuation, Ultrametric Topology, and Canonical Real-Closed Hahn Fields)**: the skeleton group $(S_{\mathcal{N}}, +, <)$, the Archimedean Hahn valuation $\lambda : \mathcal{N} \to \mathbb{R} \cup \{\infty\}$, the ultrametric $\Lambda(x, y) = \exp(-\lambda(x - y))$ and its equivalence with the order topology, ultrametric series convergence and triangular double-sum interchange, the canonical real-closed Hahn series field $\mathbb{R}\llbracket \mathbb{Q} \rrbracket$ (`Lex (HahnSeries ℚ ℝ)`), and the Levi-Civita subfield $\mathcal{R}$.
- **Section 2 (One-Variable and Multivariate $\mathrm{WLUD}$ Calculus)**: all one-variable definitions ($\mathrm{WLUD}$, $\mathrm{WLUD}^k$, $\mathrm{WLUD}^\infty$), $C^1$/$C^2$ regularity, closure under $+, -, \cdot, \circ$, polynomial inclusion, the one-variable Inverse Function Theorem, Local Intermediate Value Theorem, Local Mean Value Theorem, L'Hôpital's Rule, a counterexample and adjusted formulation for Taylor's Theorem with Remainder (see `## Formalization Notes`), and the multivariate $\mathrm{WLUD}$ map definitions, $C^1$ regularity, algebraic/compositional closure, polynomial inclusion, coordinate-splitting Jacobian determinant identity $J\boldsymbol{G}(\boldsymbol{t}) = \tilde{J}\boldsymbol{\Phi}(\boldsymbol{t})$, the multivariate Inverse Function Theorem, and the multivariate Implicit Function Theorem.
- **Section 3 (Analyticity of One-Variable and Multivariate $\mathrm{WLUD}^\infty$ Functions)**: the main one-variable analyticity theorem (including term-by-term differentiation of convergent power series), the multivariate scalar $\mathrm{WLUD}$, $\mathrm{WLUD}^k$, and $\mathrm{WLUD}^\infty$ definitions, the main multivariate analyticity theorem, and explicit non-polynomial rational $\mathrm{WLUD}^\infty$ analyticity witnesses on $\mathbb{R}\llbracket \mathbb{Q} \rrbracket$.

## Section-to-Module Mapping

| Paper Section | Lean Module (`Papers.arxiv_2108_12933.*`) | Contents |
|:--- |:--- |:--- |
| Section 1, Section 3 | [`HahnValuation.lean`](Papers/arxiv_2108_12933/HahnValuation.lean) | Skeleton group, valuation $\lambda$, ultrametric $\Lambda$, order-topology equivalence, series interchange, $\mathbb{R}\llbracket\mathbb{Q}\rrbracket$, Levi-Civita field $\mathcal{R}$ |
| Section 2 | [`OneVariableDefs.lean`](Papers/arxiv_2108_12933/OneVariableDefs.lean) | Ordered-field derivatives, iterated derivatives, Taylor polynomials, $\mathrm{WLUD}$, $\mathrm{WLUD}^k$, $\mathrm{WLUD}^\infty$ |
| Section 2 | [`OneVariableWLUD.lean`](Papers/arxiv_2108_12933/OneVariableWLUD.lean) | $C^1$/$C^2$ regularity and $+, -, \cdot, \circ$ closure of $\mathrm{WLUD}$ functions |
| Section 2, Section 3 | [`OneVariableWLUDOrder.lean`](Papers/arxiv_2108_12933/OneVariableWLUDOrder.lean) | $+, -, \cdot, \circ$ closure of $\mathrm{WLUD}^2$, polynomial $\mathrm{WLUD}^\infty$, rational witness $(1 - x)^{-1}$ |
| Section 2 | [`OneVariableCalculus.lean`](Papers/arxiv_2108_12933/OneVariableCalculus.lean) | One-variable Inverse Function, Local IVT, Local MVT, L'Hôpital's Rule, and repaired Taylor Remainder Theorem |
| Section 2 | [`OneVariableTaylorErratum.lean`](Papers/arxiv_2108_12933/OneVariableTaylorErratum.lean) | Counterexample to unamended Taylor's Theorem with Remainder when $f^{(k+2)}(x) = 0$ |
| Section 3 | [`OneVariableAnalyticity.lean`](Papers/arxiv_2108_12933/OneVariableAnalyticity.lean) | Term-by-term power-series differentiation and one-variable $\mathrm{WLUD}^\infty$ analyticity (`analytic_of_isWLUDInftyAt`) |
| Section 2, Section 3 | [`SeveralVariablesDefs.lean`](Papers/arxiv_2108_12933/SeveralVariablesDefs.lean) | Max norm, partial/Fréchet derivatives, Jacobians, coordinate splitting, multivariate $\mathrm{WLUD}$, $\mathrm{WLUD}^k$, $\mathrm{WLUD}^\infty$ |
| Section 2, Section 3 | [`SeveralVariablesCalculus.lean`](Papers/arxiv_2108_12933/SeveralVariablesCalculus.lean) | Multivariate derivative rules, chain rule, block Jacobian determinant $J\boldsymbol{G}(\boldsymbol{t}) = \tilde{J}\boldsymbol{\Phi}(\boldsymbol{t})$, directional operators |
| Section 2 | [`SeveralVariablesWLUD.lean`](Papers/arxiv_2108_12933/SeveralVariablesWLUD.lean) | $C^1$ regularity and algebraic/compositional closure of multivariate $\mathrm{WLUD}$ maps |
| Section 2 | [`SeveralVariablesInverseImplicit.lean`](Papers/arxiv_2108_12933/SeveralVariablesInverseImplicit.lean) | Multivariate Inverse Function Theorem (`multivariate_inverse_function_theorem`) and Implicit Function Theorem (`implicit_function_theorem`) |
| Section 2, Section 3 | [`SeveralVariablesExamples.lean`](Papers/arxiv_2108_12933/SeveralVariablesExamples.lean) | Multivariate polynomial $\mathrm{WLUD}^\infty$ inclusion and two-variable rational witness $(1 - x_0 - x_1)^{-1}$ |
| Section 3 | [`SeveralVariablesAnalyticity.lean`](Papers/arxiv_2108_12933/SeveralVariablesAnalyticity.lean) | Multivariate $\mathrm{WLUD}^\infty$ analyticity (`analytic_of_isWLUDMvInftyAt`) and non-polynomial witness on $\mathbb{R}\llbracket\mathbb{Q}\rrbracket$ |

## Main Formalized Declarations

- `Papers.arxiv_2108_12933.Nonarchimedean.inverse_function_theorem`: one-variable Inverse Function Theorem for $\mathrm{WLUD}$ functions with $f'(x_0) \neq 0$.
- `Papers.arxiv_2108_12933.Nonarchimedean.local_intermediate_value_theorem`: Local Intermediate Value Theorem.
- `Papers.arxiv_2108_12933.Nonarchimedean.local_mean_value_theorem`: Local Mean Value Theorem for $\mathrm{WLUD}^2$ functions with $f''(x_0) \neq 0$.
- `Papers.arxiv_2108_12933.Nonarchimedean.lhopital_rule`: non-Archimedean L'Hôpital's Rule.
- `Papers.arxiv_2108_12933.Nonarchimedean.taylor_theorem_with_remainder`: repaired one-variable Taylor's Theorem with Remainder assuming $f^{(k+2)}(x) \neq 0$.
- `Papers.arxiv_2108_12933.Nonarchimedean.multivariate_inverse_function_theorem`: multivariate Inverse Function Theorem for $\mathrm{WLUD}$ maps $\boldsymbol{g} : A \to \mathcal{N}^n$ with $J\boldsymbol{g}(\boldsymbol{t}_0) \neq 0$.
- `Papers.arxiv_2108_12933.Nonarchimedean.implicit_function_theorem`: multivariate Implicit Function Theorem for $\mathrm{WLUD}$ maps $\boldsymbol{\Phi} : A \to \mathcal{N}^m$ with $\boldsymbol{\Phi}(\boldsymbol{t}_0) = \boldsymbol{0}$ and $\tilde{J}\boldsymbol{\Phi}(\boldsymbol{t}_0) \neq 0$.
- `Papers.arxiv_2108_12933.Nonarchimedean.analytic_of_isWLUDInftyAt`: analyticity and Taylor series expansion on a neighborhood of $x_0$ for one-variable $\mathrm{WLUD}^\infty$ functions satisfying $\limsup_{j \to \infty} (-\lambda(f^{(j)}(x_0))/j) < \infty$ and $\limsup_{k \to \infty} \lambda(\delta_k) < \infty$.
- `Papers.arxiv_2108_12933.Nonarchimedean.analytic_of_isWLUDMvInftyAt`: analyticity and multivariate Taylor series expansion on a neighborhood of $\boldsymbol{x}_0$ for multivariate $\mathrm{WLUD}^\infty$ functions satisfying the partial-derivative and radius valuation growth bounds.
