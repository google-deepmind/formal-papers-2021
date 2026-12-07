# Existence of the Solution to the Quadratic Bilinear Equation Arising from a Class of Quadratic Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bo Yu, Ning Dong, and Qiong Tang, *"Existence of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical Systems"* (`arXiv:2107.03847v1`, 2021). All definitions, intermediate lemmas, propositions, theorems, and examples are formalized inside `namespace Papers.arxiv_2107_03847` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Existence of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical Systems*
- **Author(s)**: Bo Yu, Ning Dong, Qiong Tang
- **Copyright**: Copyright © 2021 Bo Yu, Ning Dong, and Qiong Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03847 (`arXiv:2107.03847v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The source paper studies continuous-time single-input quadratic bilinear dynamical systems whose quadratic nonlinearity is expressed via the Hadamard (entrywise) product rather than the Kronecker product:
$$\dot{x}(t) = A x(t) + (G x(t)) \circ (F x(t)) + M x(t) u(t) + B u(t), \qquad y(t) = C x(t), \qquad x(0) = 0,$$
and the associated quadratic bilinear algebraic matrix equation with Hadamard product (QBEH) for the reachability Gramian $X \in \mathbb{R}^{N \times N}$:
$$\mathcal{Q}(X) = A X + X A^\top + D + M X M^\top + (G X G^\top) \circ (F X F^\top) = 0, \qquad D = B B^\top.$$

Every mathematical result in `arXiv:2107.03847v1` is formalized under standard Lean axioms:

1. **Section 1 (Preliminaries & Diode Circuit Block Structure)**:
   - Equivalence between the Kronecker-product system / algebraic equation and the Hadamard-product formulation (`hadamardKroneckerMatrix`, `qbshDrift_eq_kronecker`, `qbehResidual_eq_kronecker`), plus the $2n \times 2n$ diode transmission-line block-matrix factorization (`circuitStateMatrix`, `circuitQuadraticMatrix`, `qbshDrift_circuit_inl`, `qbshDrift_circuit_inr`).
   - Spectral characterization of Hurwitz stability and semi-stability (`isHurwitzStable_iff_spectrum`, `IsHurwitzSemistable`, `isHurwitzSemistable_iff_spectrum`, `exists_isHurwitzSemistable_not_isHurwitzStable_fin_two`).
   - Continuous-time Lyapunov operator $\mathcal{L}(X) = A X + X A^\top$, improper Bochner integral $\int_0^\infty e^{Av} Q e^{A^\top v}\,dv$, unique symmetric solvability for Hurwitz-stable $A$, and Loewner-order inverse positivity (Lemmas 1.2 and 1.3).
   - Hadamard product definiteness (Lemma 1.4), including a $2 \times 2$ counterexample to the unguarded second sentence of Lemma 1.4(2) and the Oppenheim–Schur strictness repair (`exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two`, `posDef_hadamard_of_posDef_right`, `posDef_hadamard_of_posSemidef_right`).
2. **Section 2 (Volterra Series & Reachability Gramian Equation)**:
   - Variation-of-constants integral representation and third-order Volterra series expansion for continuous QBSH trajectories (Proposition 2.1: `qbsh_integralEq`, `qbsh_volterra_second_order`, `qbsh_volterra_third_order`).
   - Recursive Volterra kernels $L_k$ and multi-dimensional Gramian integrals $X_k$ satisfying the recursive Lyapunov identities and positive semidefiniteness (`VolterraCol`, `volterraKernel`, `volterraGramianTerm`, `continuousLyapunovMap_volterraGramianTerm_one`, `continuousLyapunovMap_volterraGramianTerm_two`, `continuousLyapunovMap_volterraGramianTerm_succ_three`).
   - Proof that $X = \sum_{k=1}^\infty X_k$ satisfies $0 \le X$ and $\mathcal{Q}(X) = 0$ whenever the series is summable (`qbehResidual_tsum_volterraGramian_eq_zero`), a $1 \times 1$ Hurwitz-stable counterexample where the series diverges and no real solution exists (`exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol`), an operator-norm small-input summability theorem via a quadratic majorant (`summable_volterraGramian_of_small_norm`, `qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm`), and the symmetric congruence decomposition of Remark (2) (`hadamard_conj_eq_sum_congruence`).
3. **Section 3 (Fixed-Point Existence & Linear Convergence Rate)**:
   - Loewner-order closedness and monotone convergence theorem (`isClosed_loewner_nonneg`, `tendsto_of_antitone_loewner`), proving monotone convergence of the fixed-point iteration $\mathcal{L}(X_{k+1}) = -(G X_k G^\top) \circ (F X_k F^\top) - M X_k M^\top - D$ to a positive semidefinite (and positive definite when $Z > 0$) maximal solution $X^\ast \ge Z$ among positive semidefinite solutions, together with a $3 \times 3$ counterexample for indefinite symmetric solutions and the $Z = 0$ specialization (Theorem 3.1 & Remark (2): `qbehIterSeq_monotone_invariants`, `tendsto_qbehIterSeq_solves_qbeh`, `tendsto_qbehIterSeq_posDef_of_posDef`, `qbehIterSeq_limit_maximal`, `exists_qbeh_symmetric_sol_not_le_limit_fin_three`, `tendsto_qbehIterSeq_solves_qbeh_of_zero_lower`).
   - Fréchet derivative $\mathcal{F}'_{X^\ast} = -\mathcal{L}^{-1} \mathcal{M}_{X^\ast}$ and asymptotic R-linear convergence $\limsup_{k \to \infty} \nu(X_k - X^\ast)^{1/k} \le \rho(\mathcal{L}^{-1}\mathcal{M}_{X^\ast}) < 1$ for every matrix norm $\nu$ (Theorem 3.2: `hasFDerivAt_qbehIterStep`, `limsup_rpow_norm_sub_le_gelfandRadius`, `limsup_rpow_seminorm_sub_le_gelfandRadius`), counterexamples when Hurwitz stability or iterate convergence is omitted (`exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two`, `exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one`), and a non-degenerate $2 \times 2$ witness satisfying all hypotheses of Theorems 3.1 and 3.2 jointly (`exists_nondegenerate_fin_two_qbeh_convergence`).

Five minor statement and formula discrepancies in `arXiv:2107.03847v1` are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2107_03847.lean` | Top-level export module importing all formalization components. |
| `Papers/arxiv_2107_03847/Preliminaries.lean` | Kronecker–Hadamard equivalence, QBSH trajectories, QBEH residual, Hurwitz stability/semi-stability, and continuous Lyapunov integral solvability (Section 1). |
| `Papers/arxiv_2107_03847/HadamardOrder.lean` | Hadamard telescoping, congruence monotonicity, Lemma 1.4(2) counterexample and Oppenheim–Schur strictness, and Loewner monotone convergence (Section 1 & Section 3). |
| `Papers/arxiv_2107_03847/VolterraExpansion.lean` | Variation-of-constants integral equation and third-order Volterra trajectory expansion (Section 2, Proposition 2.1). |
| `Papers/arxiv_2107_03847/VolterraGramian.lean` | Columnwise Khatri–Rao product, recursive Volterra kernels $L_k$, Bochner Gramian integrals $X_k$, and recursive Lyapunov equations (Section 2, Theorem 2.2). |
| `Papers/arxiv_2107_03847/VolterraGramianConvergence.lean` | QBEH satisfaction for summable Gramian series, divergence counterexample, small-input summability, and Remark (2) congruence decomposition (Section 2, Theorem 2.2). |
| `Papers/arxiv_2107_03847/FixedPointExistence.lean` | Fixed-point iteration, monotone convergence and maximality (Theorem 3.1), Fréchet derivative, and R-linear convergence in arbitrary matrix norms (Theorem 3.2). |
| `Papers/arxiv_2107_03847/ExamplesAndApplications.lean` | Diode transmission-line block matrices (Section 1), zero lower-bound specialization (Section 3, Remark (2)), and non-degenerate $2 \times 2$ convergence witness. |

## Formalization Notes

This section records mathematical statement discrepancies and typographical slips identified in the compiled LaTeX source (`main.tex`) of Bo Yu, Ning Dong, and Qiong Tang, *"Existence of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical Systems"* (`arXiv:2107.03847v1`, 2021), together with their formal resolutions in `Papers.arxiv_2107_03847`.

### 1. Strict Positive Definiteness in Lemma 1.4(2) (``, Section 1, lines 197–198)

- **Source statement**: For symmetric matrices $A, B \in \mathbb{R}^{N \times N}$, item 2 of Lemma 1.4 states: *"If $A \ge 0$ and $B \ge 0$, then $A \circ B \ge 0$. Moreover, $A \circ B > 0$ when $A$ has no zero row."*
- **Discrepancy**: While $A \ge 0$ and $B \ge 0$ always imply $A \circ B \ge 0$ (the Schur product theorem), the second sentence does not hold without requiring strict positive definiteness $B > 0$ (or symmetrically $A > 0$ with no zero row in $B$). For $N = 2$, taking the rank-one all-ones matrices
  $$A = B = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$$
  gives $A \ge 0$, $B \ge 0$, and no zero rows in $A$ or $B$, yet $A \circ B = A$ has determinant $0$ and is not positive definite.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2107_03847.exists_posSemidef_forall_row_ne_zero_not_posDef_hadamard_fin_two` in `Papers/arxiv_2107_03847/HadamardOrder.lean`.
  - Repaired Oppenheim–Schur strictness criteria ($A \ge 0$ with no zero row and $B > 0$, or $A > 0$ and $B \ge 0$ with no zero row): `Papers.arxiv_2107_03847.posDef_hadamard_of_posDef_right` and `Papers.arxiv_2107_03847.posDef_hadamard_of_posSemidef_right` in `Papers/arxiv_2107_03847/HadamardOrder.lean`.

### 2. Integrand Indices in Intermediate Expansion `\eqref{xtt}` (Section 2, line 236)

- **Source statement**: In the proof of Proposition 2.1 (``), the intermediate second-order expansion `\eqref{xtt}` prints the triple-integral quadratic term with $e^{A t_1} B$ in both Hadamard factors, whereas Proposition 2.1 (`\eqref{xt}`, line 216) states the formula with $(G e^{A t_2} B) \circ (F e^{A t_3} B) u(t - t_1 - t_2) u(t - t_1 - t_3)$.
- **Discrepancy**: Substituting the first-order term $\int_0^{t - t_1} e^{A \tau} B u(t - t_1 - \tau)\,d\tau$ into $(G x(t - t_1)) \circ (F x(t - t_1))$ produces the product of two independent integrals over $t_2, t_3 \in [0, t - t_1]$ with exponentials $e^{A t_2}$ and $e^{A t_3}$, matching `\eqref{xt}` rather than the repeated $t_1$ in `\eqref{xtt}`.
- **Formalization**: `Papers.arxiv_2107_03847.volterraTerm2Quad` and `Papers.arxiv_2107_03847.qbsh_volterra_second_order` in `Papers/arxiv_2107_03847/VolterraExpansion.lean` formalize the exact second-order identity matching `\eqref{xt}`.

### 3. Series Summability Hypothesis and Index Typo in Theorem 2.2 (``, Section 2, lines 261–308)

- **Source statement**: Theorem 2.2 states that for any stable matrix $A$ in the QBSH `\eqref{qbs}`, the Volterra Gramian series
  $$X = \sum_{i=1}^\infty \left(\int_0^\infty \cdots \int_0^\infty L_i(t_1, \dots, t_i) L_i(t_1, \dots, t_i)^\top \, dt_1 \cdots dt_i\right)$$
  satisfies the QBEH `\eqref{qbe}`, and in lines 297 and 301 (`\eqref{eqxk}`) writes $M X_i M^\top$ inside the Lyapunov equation for $X_i$ ($i \ge 3$).
- **Discrepancies**:
  1. **Summability / small-input condition**: Hurwitz stability of $A$ alone does not ensure convergence of $\sum_{i=1}^\infty X_i$ or existence of a real solution to $\mathcal{Q}(X) = 0$. For the $1 \times 1$ Hurwitz-stable system $A = -1$, $G = 1$, $F = 1$, $M = 0$, and $b = 3$ ($D = 9$), the QBEH reduces to $x^2 - 2x + 9 = 0$, which has no real solution, and the Volterra Gramian series diverges.
  2. **Index shift in `\eqref{eqxk}`**: In the derivation for $i \ge 3$, line 296 integrates $L_{i-1} L_{i-1}^\top$ to obtain $M X_{i-1} M^\top$ (which is summed in line 305 to recover $M (\sum_{i=1}^\infty X_i) M^\top$), whereas lines 297 and 301 print $M X_i M^\top$.
- **Formalization**:
  - Divergence counterexample: `Papers.arxiv_2107_03847.exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol` in `Papers/arxiv_2107_03847/VolterraGramianConvergence.lean`.
  - Conditional QBEH theorem under summability and unconditional small-norm convergence theorem: `Papers.arxiv_2107_03847.qbehResidual_tsum_volterraGramian_eq_zero`, `Papers.arxiv_2107_03847.summable_volterraGramian_of_small_norm`, and `Papers.arxiv_2107_03847.qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm` in `Papers/arxiv_2107_03847/VolterraGramianConvergence.lean`.
  - Exact recursive Lyapunov equation with $M X_{i-1} M^\top$ for $i = k + 3$: `Papers.arxiv_2107_03847.volterraGramianTerm_succ_three` and `Papers.arxiv_2107_03847.continuousLyapunovMap_volterraGramianTerm_succ_three` in `Papers/arxiv_2107_03847/VolterraGramian.lean`.

### 4. Positive Semidefiniteness Restriction in Theorem 3.1(2) Maximality (``, Section 3, line 334)

- **Source statement**: Theorem 3.1(2) states that $\lim_{k\to\infty} X_k = X^\ast$ is a positive (semi-)definite solution to the QBEH `\eqref{qbe}`, and adds: *"Especially, $X^\ast$ is the maximal solution if $X_0$ is an upper bound for all solutions."*
- **Discrepancy**: Maximality of $X^\ast$ holds among positive semidefinite solutions $Y \ge 0$ (where congruence and the Hadamard product preserve the Loewner order), rather than among arbitrary indefinite symmetric solutions. For $N = 3$ with
  $$A = \mathrm{diag}(-1, -1, -2), \quad G = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}, \quad F = \begin{pmatrix} 0 & 1 & 0 \\ 4 & 0 & 4 \\ 0 & 0 & 0 \end{pmatrix}, \quad M = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 2 & 0 \end{pmatrix}, \quad b = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix},$$
  $Z = 0$, and $X_0 = \mathrm{diag}(2, 0, 0)$, all hypotheses of Theorem 3.1 hold, every symmetric solution $W$ of $\mathcal{Q}(W) = 0$ lies in $\{\mathrm{diag}(1/2, 0, 0),\, \mathrm{diag}(5/8, -1/2, -1/2),\, \mathrm{diag}(13/8, -3/2, -3/2)\}$ and satisfies $W \le X_0$, and $X_k \to X^\ast = \mathrm{diag}(1/2, 0, 0)$, yet the indefinite symmetric solution $Y = \mathrm{diag}(5/8, -1/2, -1/2)$ fails $Y \le X^\ast$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2107_03847.exists_qbeh_symmetric_sol_not_le_limit_fin_three` in `Papers/arxiv_2107_03847/FixedPointExistence.lean`.
  - Repaired maximality theorem among positive semidefinite solutions ($0 \le Y$): `Papers.arxiv_2107_03847.qbehIterSeq_limit_maximal` in `Papers/arxiv_2107_03847/FixedPointExistence.lean`.

### 5. Stability and Convergence Hypotheses in Theorem 3.2 (``, Section 3, lines 378–386)

- **Source statement**: Theorem 3.2 states that if $X^\ast$ is a solution to the QBEH, $\{X_k\}$ is produced by the iteration `\eqref{fix}`, and $\rho(\mathcal{L}^{-1} \mathcal{M}_{X^\ast}) < 1$, then $\limsup_{k \to \infty} \sqrt[k]{\|X_k - X^\ast\|} \le \rho(\mathcal{L}^{-1} \mathcal{M}_{X^\ast}) < 1$.
- **Discrepancy**:
  1. **Invertibility of $\mathcal{L}$**: $A$ must be Hurwitz stable (as in Theorem 3.1) so that $\mathcal{L}(X) = A X + X A^\top$ is invertible; for the Hurwitz semi-stable matrix $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, $\mathcal{L}(I_2) = 0$.
  2. **Convergence $X_k \to X^\ast$**: Since the proof linearizes $\mathcal{F}$ locally around $X^\ast$, the iterate sequence $\{X_k\}$ must converge to $X^\ast$ (for example via Theorem 3.1). On $N = 1$ with $A = -1$, $G = F = 1$, $M = 0$, $D = 3/4$, $Z = 0$, $X_0 = 3/2$, and $X^\ast = 1/2$, all hypotheses of Theorem 3.1 hold and $\rho(\mathcal{L}^{-1}\mathcal{M}_{X^\ast}) = 1/2 < 1$, yet $X_k = 3/2$ for all $k$ and $\limsup_{k \to \infty} \|X_k - X^\ast\|^{1/k} = 1 > 1/2$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2107_03847.exists_isHurwitzSemistable_continuousLyapunovMap_not_injective_fin_two` and `Papers.arxiv_2107_03847.exists_qbeh_sol_not_tendsto_limsup_rpow_gt_gelfandRadius_fin_one` in `Papers/arxiv_2107_03847/FixedPointExistence.lean`.
  - Repaired linear convergence theorems: `Papers.arxiv_2107_03847.limsup_rpow_norm_sub_le_gelfandRadius` and `Papers.arxiv_2107_03847.limsup_rpow_seminorm_sub_le_gelfandRadius` in `Papers/arxiv_2107_03847/FixedPointExistence.lean`.
