# Closed Form Equations for Triangular Numbers Multiple of Other Triangular Numbers (`arXiv:2102.12392v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Pletser, *"Closed Form Equations for Triangular Numbers Multiple of Other Triangular Numbers"* (`arXiv:2102.12392v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Closed Form Equations for Triangular Numbers Multiple of Other Triangular Numbers*
- **Author(s)**: Vladimir Pletser
- **Copyright**: Copyright © 2021 Vladimir Pletser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12392 (`arXiv:2102.12392v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, recurrence relations, general closed-form solutions, and explicit multiplier specializations in `main.tex` (`arXiv:2102.12392v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (`Defs.lean`)**: Integer and real triangular numbers $T_t = t(t+1)/2$, negative-index reflection $T_{-t} = T_{t-1}$, the Diophantine relation $T_\xi = k T_t$ (``), complete classifications for $k = 0$ and $k = 1$, finiteness and upper bounds for squared integer multipliers $k = m^2$ ($m \ge 2$) alongside a counterexample at $k = 6930^2$ to the paper's uniqueness claim for squared multipliers, infinitude of positive solutions for positive non-square $k$, uniqueness of rank-$r$ recurrence solutions from $2r$ consecutive initial values, integer recurrence propagation, and derivation of the triangular-value recurrences (``, ``) from the index recurrences (``, ``).
- **Section 2.1 (`GeneralClosedForm.lean`)**: Characteristic polynomial factorization (``, ``), characteristic roots $\alpha, \beta$ (``, ``) with $(\alpha\beta)^r = 1$, cyclotomic and trigonometric root factorizations of $x^r - \alpha^r$ for odd $r = 2\rho + 1$ (``) and even $r = 2\rho$ (``), general homogeneous and particular ($t_p = -1/2$) recurrence solutions (``, ``, including analysis of the upper summation index typo in ``), and Fourier completeness showing every solution of the rank-$r$ recurrence belongs to the closed-form family.
- **Section 2.2 (`RankOneExamples.lean`)**: General closed-form solution for rank $r = 1$ ($\rho = 0$) and complete closed-form equations for $t_n, \xi_n, T_{t_n}, T_{\xi_n}$ in the cases $k = 2$ ($\kappa = 2$) and $k = 3$ ($\kappa = 1$).
- **Section 2.3 (`RankTwoExamples.lean`)**: General closed-form solution for rank $r = 2$ ($\rho = 1$), complete closed-form equations and even/odd parity reductions for $k = 5$ ($\kappa = 8$) and $k = 8$ ($\kappa = 16$), including the repaired odd-$n$ expression for $T_{\xi_n}$ (`k = 8`).
- **Sections 2.4–2.5 (`HigherRankExamples.lean`)**: General closed-form solutions for rank $r = 3$ ($\rho = 1$, with repaired constant $A'$) and rank $r = 4$ ($\rho = 2$, including residue-class reductions modulo $4$), together with parameters, closed-form/integer-recurrence equivalence, and infinite integer solution families for $k = 10$ ($r = 3$) and $k = 13$ ($r = 4$).

See [Formalization Notes](#formalization-notes) for statement discrepancies identified and repaired during formalization.

## Module Map

- `Papers/arxiv_2102_12392.lean` — root umbrella exporting all formalization modules.
- `Papers/arxiv_2102_12392/Defs.lean` — triangular numbers, square-multiplier bounds and counterexample, and rank-$r$ recurrence theory.
- `Papers/arxiv_2102_12392/GeneralClosedForm.lean` — characteristic roots, cyclotomic/trigonometric factorizations, and general odd/even closed-form solutions and completeness.
- `Papers/arxiv_2102_12392/RankOneExamples.lean` — general $r = 1$ closed form and explicit formulas for $k = 2$ and $k = 3$.
- `Papers/arxiv_2102_12392/RankTwoExamples.lean` — general $r = 2$ closed form and explicit formulas for $k = 5$ and $k = 8$.
- `Papers/arxiv_2102_12392/HigherRankExamples.lean` — general $r = 3$ and $r = 4$ closed forms and infinite integer solution families for $k = 10$ and $k = 13$.

## Formalization Notes

Formalization notes on compiled equations in `main.tex` (`arXiv:2102.12392v1`, Vladimir Pletser, *Closed Form Equations for Triangular Numbers Multiple of Other Triangular Numbers*) that require minor algebraic repairs to satisfy the paper's defining recurrence and boundary conditions.

### 1. Non-Uniqueness of Positive Solutions for Squared Multipliers (`main.tex:20-21, 44-46`)

- **Source location**: `main.tex`, Abstract (`main.tex:20-21`) and Section 1 (`main.tex:44-46`).
- **Discrepancy**: The paper states that when $k$ is a squared integer, there is either no or only one positive solution of $T_\xi = k T_t$, depending on the value of $k$. While the set of non-negative solutions is always finite for $k = m^2$ with $m \ge 2$ and contains no positive solutions for $2 \le m \le 5$, uniqueness fails for larger squares: for $k = 6930^2$, both $(t, \xi) = (1, 9800)$ and $(t, \xi) = (1732, 12006224)$ are distinct positive integer solutions of $T_\xi = 6930^2 T_t$.
- **Lean formalization**:
  - Finiteness & small-$m$ classification: `Papers.arxiv_2102_12392.isTriangularMultiple_sq_bound`, `Papers.arxiv_2102_12392.isTriangularMultiple_sq_finite`, and `Papers.arxiv_2102_12392.isTriangularMultiple_sq_le_five` in `Papers/arxiv_2102_12392/Defs.lean`.
  - Counterexample: `Papers.arxiv_2102_12392.isTriangularMultiple_sq_two_pos_solutions_counterexample` in `Papers/arxiv_2102_12392/Defs.lean`.

### 2. Upper Summation Limit in Even-Rank Homogeneous Solution (`main.tex:120-122`)

- **Source location**: `main.tex`, Section 2.1, equation `` (`main.tex:120-122`).
- **Discrepancy**: In the general homogeneous solution $t_{h_n}$ for even rank $r = 2\rho$, the second trigonometric sum (multiplying $\beta^n$) is printed with upper limit $\sum_{j=1}^{\rho}$ (`main.tex:120`) rather than $\sum_{j=1}^{\rho-1}$ (compare `` at `main.tex:110` and the statement at `main.tex:122` that $2r$ boundary conditions determine the $2r$ constants). For any $\rho \ge 1$, the extra $j = \rho$ term has $\sin(n\rho\pi/\rho) = \sin(n\pi) = 0$ (leaving $B_\rho'''$ completely arbitrary) and $\cos(n\rho\pi/\rho) = (-1)^n$ (duplicating $(-1)^n B'$).
- **Lean formalization**:
  - Underdetermination witnesses: `Papers.arxiv_2102_12392.generalEvenHomog_paper_eq_generalEvenHomog`, `Papers.arxiv_2102_12392.generalEvenHomog_paper_underdetermined`, and `Papers.arxiv_2102_12392.generalEvenHomog_paper_underdetermined_cos` in `Papers/arxiv_2102_12392/GeneralClosedForm.lean`.
  - Repaired definition & completeness: `Papers.arxiv_2102_12392.generalEvenHomog`, `Papers.arxiv_2102_12392.generalEvenComplete_isRankRecurrence`, and `Papers.arxiv_2102_12392.exists_generalEvenComplete_of_isRankRecurrence` in `Papers/arxiv_2102_12392/GeneralClosedForm.lean`.

### 3. Omitted Square in Odd-`n` Closed Form for `T_{\xi_n}` when `k = 8` (`main.tex:302`)

- **Source location**: `main.tex`, Section 2.3.2, line 302.
- **Discrepancy**: For $k = 8$ ($r = 2$), the general closed-form equation (`main.tex:293-294`) gives for odd $n$:
  $$T_{\xi_n} = \frac{1}{32}\left((57 + 40\sqrt{2})(1+\sqrt{2})^{4n} + (57 - 40\sqrt{2})(1-\sqrt{2})^{4n}\right) - \frac{9}{16}.$$
  Since $(5 \pm 4\sqrt{2})^2 = 57 \pm 40\sqrt{2}$, the odd-$n$ specialization at `main.tex:302` omits the exponent $2$ on $(5 \pm 4\sqrt{2})$, printing $(5 + 4\sqrt{2})$ and $(5 - 4\sqrt{2})$. At $n = 1$ (where $t_1 = 5$, $\xi_1 = 15$, and $T_{\xi_1} = T_{15} = 120$), the un-squared expression evaluates to $43/4 \neq 120$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2102_12392.k8_Txi_odd_paper_counterexample` in `Papers/arxiv_2102_12392/RankTwoExamples.lean`.
  - Repaired statement: `Papers.arxiv_2102_12392.k8_Txi_odd` in `Papers/arxiv_2102_12392/RankTwoExamples.lean` (using $(5 \pm 4\sqrt{2})^2$).

### 4. Omitted Exponent on `\alpha` in Rank-`3` Constant `A'` (`main.tex:321`)

- **Source location**: `main.tex`, Section 2.4, line 321.
- **Discrepancy**: In the six-constant linear system for rank $r = 3$ determined by the boundary conditions $t_0 = t_{-1} = 0$, $t_1 = t_{-2}$, and $t_2 = t_{-3}$ (`main.tex:316-326`), the constant $A'$ is printed with leading numerator term $\alpha(2\alpha + \beta^3)$ (`main.tex:321`) instead of $\alpha(2\alpha^2 + \beta^3)$ (compare $B'$ at `main.tex:324`, which carries $-\beta(\alpha^3 + 2\beta^2)$). Whenever $\alpha > 1$ and $\alpha\beta = 1$ (including the $k = 10$ specialization $\alpha = (19 + 6\sqrt{10})^{1/3}$ at `main.tex:328`), the printed expression shifts $t_0$ away from $0$ by $-\frac{2\alpha^2(\alpha - 1)}{6(\alpha^3 - \beta^3)} \neq 0$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2102_12392.rankThree_paper_A'_counterexample` in `Papers/arxiv_2102_12392/HigherRankExamples.lean`.
  - Repaired definition & boundary verification: `Papers.arxiv_2102_12392.rankThreeConstA'` and `Papers.arxiv_2102_12392.rankThreeClosedForm_boundary` in `Papers/arxiv_2102_12392/HigherRankExamples.lean`.

### 5. Real-Branch Radical Sign Convention for `\beta` at `k = 10` and `k = 13` (`main.tex:329, 365`)

- **Source location**: `main.tex`, Sections 2.4 (`main.tex:329`) and 2.5 (`main.tex:365`).
- **Discrepancy**: For $k = 10$, `main.tex:329` writes $\beta = (19 - 6\sqrt{10})^{1/3} = (3 - \sqrt{10})^{2/3}$; since $3 - \sqrt{10} < 0$, the positive real cube root is $(\sqrt{10} - 3)^{2/3} = ((3 - \sqrt{10})^2)^{1/3} > 0$. Similarly, for $k = 13$, `main.tex:365` writes $\beta = (649 - 180\sqrt{13})^{1/4} = (18 - 5\sqrt{13})^{1/2}$; since $18 - 5\sqrt{13} < 0$, the positive real fourth root is $(5\sqrt{13} - 18)^{1/2} = ((18 - 5\sqrt{13})^2)^{1/4} > 0$.
- **Lean formalization**:
  - Radical identities and positive real root evaluations: `Papers.arxiv_2102_12392.k10_beta_pow_identity`, `Papers.arxiv_2102_12392.k10_charRootBeta_eq`, `Papers.arxiv_2102_12392.k13_beta_pow_identity`, and `Papers.arxiv_2102_12392.k13_charRootBeta_eq` in `Papers/arxiv_2102_12392/HigherRankExamples.lean`.
