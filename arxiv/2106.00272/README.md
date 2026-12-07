# On Polynomial Solutions of PDE (`arXiv:2106.00272v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anna R. Gharibyan and Hakop A. Hakopian, *On polynomial solutions of PDE* (`arXiv:2106.00272v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical adjustments and implicit hypotheses made explicit while formalizing the compiled source (`main.tex`, lines 1–368) of Anna R. Gharibyan and Hakop A. Hakopian, *On polynomial solutions of PDE* (`arXiv:2106.00272v1`).

### 1. Corollary 2.2 (Section 2, line 143): Off-by-$s$ Constant in Affine Solution Dimension

- **Source location**: Section 2, Corollary 2.2, line 143 of `main.tex` (`arXiv:2106.00272v1`).
- **Note**: For a bivariate polynomial $p \in \Pi$ with an $s$-fold zero at $O = (0, 0)$, $q \in \Pi_m$, and $k \ge m + s$, Corollary 2.2 states that the solutions of $p(D)f = q$ in $\Pi_k$ form an affine space of dimension
  $$\sigma = \frac{s(2k - s + 1)}{2}.$$
  Because $\Pi_k$ has dimension $\frac{(k+1)(k+2)}{2}$ and $p(D) : \Pi_k \to \Pi_{k-s}$ is surjective onto $\Pi_{k-s}$ of dimension $\frac{(k-s+1)(k-s+2)}{2}$, the exact dimension of the solution affine space (matching the partial sum $D_k = \sum_{i=0}^k \min(i + 1, s)$ of Theorem 1.5 for $k \ge s$) is
  $$\sigma = \frac{(k+1)(k+2)}{2} - \frac{(k-s+1)(k-s+2)}{2} = \frac{s(2k - s + 3)}{2},$$
  which exceeds the printed expression by $s$. (The expression $\frac{s(2k - s + 1)}{2}$ equals $D_{k-1}$ rather than $D_k$.)
- **Counterexample**: Take $p(x, y) = x$ (so $O = (0, 0)$ is a $1$-fold zero, $s = 1$), $q(x, y) = 0$ ($m = 0$), and $k = 1 \ge m + s = 1$ over $\mathbb{Q}$. Inside $\Pi_1 = \mathrm{span}\{1, x, y\}$, the PDE $\frac{\partial f}{\partial x} = 0$ has solution space $\{c_0 + c_2 y \mid c_0, c_2 \in \mathbb{Q}\}$ of dimension $2$, whereas $\frac{1 \cdot (2 \cdot 1 - 1 + 1)}{2} = 1$. This is formalized in `Papers.arxiv_2106_00272.corollary_2_2_counterexample`.
- **Amended formalization**: `Papers.arxiv_2106_00272.corollary_2_2` states and proves the exact dimension $\frac{s(2k - s + 3)}{2}$ together with the parametric basis representation of solutions in $\Pi_k$.

### 2. Proposition 2.3 (Section 2, line 153): Implicit Nondegeneracy Hypothesis ($p \neq 0$)

- **Source location**: Section 2, Proposition 2.3, lines 153–199 of `main.tex` (`arXiv:2106.00272v1`).
- **Note**: The printed statement assumes $p \in \overline{\Pi}_n$ and $q \in \overline{\Pi}_m$ without explicitly writing $p \neq 0$, although the proofs implicitly assume $p \neq 0$ (selecting a nonzero coefficient $a_k \neq 0$ in the second proof, and invoking Theorem 1.5 with zero order $s = n$ in the first proof). For $p = 0$, the equation $p(D)f = q$ has no solution whenever $q \neq 0$, and for $q = 0$ the solution space in $\overline{\Pi}_{n+m}$ has dimension $n + m + 1$ rather than $n$.
- **Formalization**: `Papers.arxiv_2106_00272.proposition_2_3` makes the nondegeneracy hypothesis `hp_ne : p ≠ 0` explicit.

### 3. Proposition 3.2 (Section 3, line 292): Implicit Nondegeneracy ($p \neq 0$) and Positive-Variable ($k \ge 1$) Hypotheses

- **Source location**: Section 3, Proposition 3.2, lines 292–340 of `main.tex` (`arXiv:2106.00272v1`).
- **Note**: As in Proposition 2.3, the statement assumes $p \in \overline{\Pi}_n^{(k)}$ and $q \in \overline{\Pi}_m^{(k)}$ without writing $p \neq 0$ in the theorem statement, though the proof explicitly uses $p \not\equiv 0$ (line 330) to deduce full rank of the associated linear system. Furthermore, the multivariate dimension formula $\dim \overline{\Pi}_d^{(k)} = \binom{d + k - 1}{k - 1}$ and the affine solution dimension $\binom{n + m + k - 1}{k - 1} - \binom{m + k - 1}{k - 1}$ require at least one variable ($k \ge 1$).
- **Formalization**: `Papers.arxiv_2106_00272.proposition_3_2` makes both `hp_ne : p ≠ 0` and `hk : 1 ≤ Fintype.card σ` explicit.

## Source & Attribution

- **Title**: *On polynomial solutions of PDE*
- **Author(s)**: Anna R. Gharibyan, Hakop A. Hakopian
- **Copyright**: Copyright © 2021 Anna R. Gharibyan, Hakop A. Hakopian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00272 (`arXiv:2106.00272v1`, submitted 2021-06-01); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All formalizable definitions, propositions, theorems, and corollaries in the compiled document (`main.tex`, lines 1–368 up to `\end{document}`) are formalized in full generality over an arbitrary field `K` of characteristic zero (or an integral domain / commutative semiring where characteristic zero is not needed), specializing directly to the bivariate case `Fin 2` treated in Sections 1–2 and the multivariate case `σ` (`Fintype.card σ = k`) treated in Section 3.

The formalization is stated directly on canonical shared polynomial and differential-operator carriers (`MvPolynomial.restrictTotalDegree`, `MvPolynomial.homogeneousSubmodule`, `MvPolynomial.homogeneousComponent`, `MvPolynomial.pderiv`, `MvPolynomial.diffOp`, `MvPolynomial.fischerBilin`, and `AffineSubspace`). All results — including the homogeneous solution-space dimension formula cited from Navasard and Vardanyan (2020) — are proved completely from scratch under standard Lean axioms.

One minor arithmetic discrepancy in Corollary 2.2 (line 143) of the preprint is documented with a compiling counterexample and proved in amended form, and two implicit nondegeneracy hypotheses in Propositions 2.3 and 3.2 are made explicit; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section & Item (`main.tex`) | Lean Module | Main Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, lines 83–91: spaces $\Pi_n$, $\overline{\Pi}_n$ & dimensions | `Papers.arxiv_2106_00272.Defs` | `MvPolynomial.restrictTotalDegree`, `finrank_restrictTotalDegree_fin_two`, `MvPolynomial.homogeneousSubmodule` |
| Sec. 1, lines 92–104: Def. 1.1 ($p_{(k)}, p^\uparrow, p_\downarrow$) & Def. 1.2 ($m$-fold zero) | `Papers.arxiv_2106_00272.Defs` | `MvPolynomial.diffOp`, `upperHomogeneousLayer`, `lowerHomogeneousLayer`, `HasZeroOrderAtOrigin`, `HasZeroOrderAt` |
| Sec. 1, lines 110–112: Theorem 1.3 | `Papers.arxiv_2106_00272.LinearityAndUniqueness` | `theorem_1_3`, `theorem_1_3_bivariate` |
| Sec. 1, lines 114–116: Corollary 1.4 | `Papers.arxiv_2106_00272.LinearityAndUniqueness` | `corollary_1_4`, `corollary_1_4_iff_coeff_zero`, `corollary_1_4_bivariate` |
| Sec. 1, lines 118–123: Theorem 1.5 | `Papers.arxiv_2106_00272.MainResults` | `theorem_1_5`, `sum_min_succ_eq`, `finrank_ker_diffOpRestrictTotalDegreeMap` |
| Sec. 2, lines 129–135 & 224–265: Theorem 2.1 | `Papers.arxiv_2106_00272.MainResults` | `theorem_2_1`, `main_results_non_vacuous` |
| Sec. 2, lines 137–148: Corollary 2.2 | `Papers.arxiv_2106_00272.MainResults` | `corollary_2_2` (repaired), `corollary_2_2_counterexample` |
| Sec. 2, lines 153–199: Proposition 2.3 | `Papers.arxiv_2106_00272.MainResults` | `proposition_2_3` |
| Sec. 2, lines 203–220: Proposition 2.4 | `Papers.arxiv_2106_00272.LinearityAndUniqueness` | `proposition_2_4`, `proposition_2_4_bivariate` |
| Sec. 3, lines 271–281: multivariate spaces $\Pi_n^{(k)}, \overline{\Pi}_n^{(k)}$ & dimensions | `Papers.arxiv_2106_00272.Defs` | `TauCeti.finrank_restrictTotalDegree`, `finrank_homogeneousSubmodule_pos_card` |
| Sec. 3, lines 283–289: Theorem 3.1 | `Papers.arxiv_2106_00272.MainResults` | `theorem_3_1` |
| Sec. 3, lines 292–340: Proposition 3.2 | `Papers.arxiv_2106_00272.MainResults` | `proposition_3_2` |
