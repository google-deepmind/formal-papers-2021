# Formalization of *Identification of linear time-invariant systems with Dynamic Mode Decomposition* (`arXiv:2109.06765`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical notes identified
while formalizing Jan Heiland and Benjamin Unger, *"Identification of linear time-invariant
systems with Dynamic Mode Decomposition"*, `arXiv:2109.06765`
(`HeiU21-ArXiv.tex`).

Every discrepancy below has a compiling Lean 4 counterexample on the exact mathematical objects of
the paper together with the repaired positive theorem. Routine typographical slips without impact
on formalized theorem statements (line 437 writing $\rank(RS)$ for $\rank(R\Sigma)$; line 550
writing $\widehat{Z} - M\widehat{X}$ for $\tilde{Z} - M\tilde{X}$; line 495 writing
$\pseudo{T\dmdX}$ without parentheses) are noted concisely in the module source-correspondence
docstrings.

---

### 1. Alternating Sign in the Binomial Expansion of Remark 2.4

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 2.1, Remark 2.4, lines
  326–328 and equation `\eqref{eq:ah-as-polynomial}` (line 333).
- **Printed expression**: The binomial expansion of $(I_{sn} - h\mathcal{A}\otimes F)^k$ is
  written as
  $$
    \sum_{\rho=0}^{k} \binom{k}{\rho} h^\rho (\mathcal{A}^\rho \otimes F^\rho).
  $$
- **Note**: Expanding $(I_{sn} + (-h)(\mathcal{A} \otimes F))^k$ by the binomial theorem
  produces the alternating factor $(-h)^\rho = (-1)^\rho h^\rho$ rather than $h^\rho$. Note that
  the subsequent polynomial-representation conclusion $A_h = \tilde{p}(F)$ ($\deg \tilde{p} \le n$)
  still holds by absorbing $(-1)^\rho$ into the coefficients.
- **Counterexample (`Papers.arxiv_2109_06765.remark24_binomial_sign_counterexample` in `RungeKuttaConvergence.lean`)**:
  Taking the 1-stage implicit Euler method (`backwardEulerTableau`), $n = 1$, $F = 1$,
  $h = 1/2$, and $k = 1$, the matrix $(I_1 - \tfrac{1}{2}(1 \otimes 1))^1 = [\tfrac{1}{2}]$
  differs from $\sum_{\rho=0}^1 \binom{1}{\rho} (\tfrac{1}{2})^\rho (1^\rho \otimes 1^\rho) = [\tfrac{3}{2}]$.
- **Amended statements (`Papers.arxiv_2109_06765.rkStageMatrix_pow`, `Papers.arxiv_2109_06765.exists_poly_ah_as_polynomial`, `Papers.arxiv_2109_06765.exists_poly_rkStepMatrix_eq` in `RungeKuttaConvergence.lean`)**:
  Proves $(I_{sn} - h(\mathcal{A} \otimes F))^k = \sum_{\rho=0}^k \binom{k}{\rho} (-h)^\rho (\mathcal{A}^\rho \otimes F^\rho)$
  for all $s, n, k \in \mathbb{N}$ and deduces $A_h = q(F)$ with $\deg q \le n$.

---

### 2. Proof Identity in Proposition 3.1

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 3.1, line 451 (proof of
  Proposition 3.1, ``).
- **Printed identity**: The chain of equalities concluding $\pseudo{(TX)}TX = \pseudo{X}X$ writes
  $\pseudo{(TX)}TX = V_T V_T^\top = V\widehat{V}\widehat{V}^\top V^\top = V V^\top = \pseudo{X}\pseudo{X}$.
- **Note**: Because $V \in \mathbb{R}^{m \times r}$ has orthonormal columns and
  $X = U\Sigma V^\top$ has pseudoinverse $\pseudo{X} = V\Sigma^{-1} U^\top$, the orthogonal
  projector $V V^\top$ equals $\pseudo{X} X \in \mathbb{R}^{m \times m}$, not
  $\pseudo{X}\pseudo{X}$ (which is undefined unless $n = m$ and differs even when $n = m$). The
  statement of Proposition 3.1 itself (line 457) holds as printed.
- **Counterexample (`Papers.arxiv_2109_06765.pinv_mul_pinv_ne_pinv_mul_example33` in `TrimmedSvdInvariance.lean`)**:
  Using the $2 \times 2$ matrix $X = \begin{bmatrix} 1 & 2 \\ 0 & 0 \end{bmatrix}$ from Example 3.3,
  $\pseudo{X} = \tfrac{1}{5}\begin{bmatrix} 1 & 0 \\ 2 & 0 \end{bmatrix}$, so
  $(\pseudo{X})^2 \ne \pseudo{X} X$.
- **Amended statements (`Papers.arxiv_2109_06765.IsTrimmedSVD.pinv_mul_eq`, `Papers.arxiv_2109_06765.pinv_mul_left_mul_eq` in `TrimmedSvdInvariance.lean`)**:
  Proves $\pseudo{X} X = D.V D.V^\top$ and $\pseudo{(TX)}(TX) = \pseudo{X} X$ for all
  $X \in \mathbb{R}^{n \times m}$ and $T \in \mathrm{GL}_n(\mathbb{R})$.

---

### 3. Transpose Typo in $(TX)^\dagger$ in Example 3.3

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 3.1, Example 3.3, line 522.
- **Printed expression**: With $TX = \begin{bmatrix} 1 & 2 \\ 1 & 2 \end{bmatrix}$, line 522
  prints
  $$
    \pseudo{(TX)} = \tfrac{1}{10}\begin{bmatrix} 1 & 2 \\ 1 & 2 \end{bmatrix}.
  $$
- **Note**: The Moore–Penrose pseudoinverse of $TX$ is the transpose
  $\tfrac{1}{10}\begin{bmatrix} 1 & 1 \\ 2 & 2 \end{bmatrix}$; indeed, the paper's subsequent
  value $\tdmdAg = T Z \pseudo{(TX)} = \tfrac{1}{5}\begin{bmatrix} 4 & 4 \\ 4 & 4 \end{bmatrix}$
  in lines 533–536 is computed using $\tfrac{1}{10}\begin{bmatrix} 1 & 1 \\ 2 & 2 \end{bmatrix}$.
- **Counterexample (`Papers.arxiv_2109_06765.pinv_example33T_mul_snapshotMatrixX_ne_transpose` in `TrimmedSvdInvariance.lean`)**:
  Proves `(example33T * snapshotMatrixX example33Snapshots).pinv ≠ (1 / 10 : ℝ) • Matrix.of ![![1, 2], ![1, 2]]`.
- **Amended statements (`Papers.arxiv_2109_06765.pinv_example33T_mul_snapshotMatrixX_example33Snapshots`, `Papers.arxiv_2109_06765.dmdMatrix_transformedSnapshots_example33` in `TrimmedSvdInvariance.lean`)**:
  Verifies `(TX).pinv = (1 / 10) • ![![1, 1], ![2, 2]]` and the resulting matrix
  `dmdMatrix (transformedSnapshots example33T example33Snapshots) = (1 / 5) • ![![4, 4], ![4, 4]]`.

---

### 4. Index Lower Bound in Corollary 3.9

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 3.3, Corollary 3.9
  (``, lines 640–648).
- **Printed statement**: Considers $x_i = \exp(i F h) x_0$ for $i = 1, \dots, m$ (with $m \ge n$)
  and states $x(ih; \tilde{x}_0) = A_{\mathrm{DMD}}^i \tilde{x}_0$ if and only if
  $\tilde{x}_0 \in \spann\{x_0, \dots, x_m\}$, without stating the quantifier over $i$.
- **Note**:
  1. Forming $X = [x_0, \dots, x_{m-1}]$ as in `\eqref{eq:DMDdata}` (line 368) requires starting
     the snapshot sequence at $i = 0$ (as reflected in the conclusion $\spann\{x_0, \dots, x_m\}$).
  2. At $i = 0$, $x(0; \tilde{x}_0) = \tilde{x}_0 = A_{\mathrm{DMD}}^0 \tilde{x}_0$ holds for
     every $\tilde{x}_0 \in \mathbb{R}^n$, even when $\tilde{x}_0 \notin \spann\{x_0, \dots, x_m\}$,
     so the "only if" direction holds for any fixed $i > 0$ (or when quantified over all $i \ge 0$).
- **Counterexample (`Papers.arxiv_2109_06765.cor39_zero_step_counterexample` in `ContinuousDmd.lean`)**:
  For $n = 2$, $m = 2$, $F = 0$, $h = 1$, $x_0 = [1, 0]^\top$, and $\tilde{x}_0 = [0, 1]^\top$,
  we have $0 < h$ and $m \ge n$, $x(0 \cdot h; \tilde{x}_0) = A_{\mathrm{DMD}}^0 \tilde{x}_0$
  holds at $i = 0$, yet $\tilde{x}_0 \notin \spann\{x_0, x_1, x_2\}$ and
  $x(1 \cdot h; \tilde{x}_0) \ne A_{\mathrm{DMD}}^1 \tilde{x}_0$.
- **Amended statements (`Papers.arxiv_2109_06765.exactDMD_flow_iff_of_pos`, `Papers.arxiv_2109_06765.exactDMD_flow_iff_forall` in `ContinuousDmd.lean`)**:
  Proves both the fixed-step equivalence for every $i > 0$ and the universal equivalence
  `(∀ i : ℕ, linearFlow F (i * h) y₀ = dmdMatrix x ^ i *ᵥ y₀) ↔ y₀ ∈ Submodule.span ℝ (Set.range x)`.

---

### 5. Implicit Midpoint Recovery Factor in Table 1

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 3.3, Table 1
  (``, line 733).
- **Printed formula**: For the implicit midpoint rule $(\alpha, \beta) = (\tfrac{1}{2}, 1)$, Table 1
  prints
  $$
    F = \frac{1}{2h}(A_{\mathrm{DMD}} - I_n)(A_{\mathrm{DMD}} + I_n)^{-1}.
  $$
- **Note**: Substituting $\alpha = \tfrac{1}{2}$ and $\beta = 1$ into Lemma 3.11
  (`\eqref{eq:reverseRKs1}`, line 716) gives
  $$
    F = -\frac{1}{h}(I_n - A_{\mathrm{DMD}})\bigl(\tfrac{1}{2}(A_{\mathrm{DMD}} + I_n)\bigr)^{-1}
      = \frac{2}{h}(A_{\mathrm{DMD}} - I_n)(A_{\mathrm{DMD}} + I_n)^{-1},
  $$
  with scalar prefactor $\frac{2}{h}$ rather than $\frac{1}{2h}$.
- **Counterexample (`Papers.arxiv_2109_06765.table1_implicitMidpoint_factor_counterexample` in `RungeKuttaInversion.lean`)**:
  For $n = 1$, $F = [1]$, $h = 1$, the implicit midpoint step matrix is $A_h = [3]$, both
  `IsSuitableStepsize` and `IsUnit (A_h + 1)` hold, `(2 / h) • ((A_h - 1) * (A_h + 1)⁻¹) = [1] = F`,
  while `(1 / (2 * h)) • ((A_h - 1) * (A_h + 1)⁻¹) = [1/4] ≠ F`.
- **Amended statements (`Papers.arxiv_2109_06765.recover_generator_implicitMidpoint` in `RungeKuttaInversion.lean`, `Papers.arxiv_2109_06765.exact_rk_dmd_implicitMidpoint` in `ContinuousDmd.lean`)**:
  Proves $F = \frac{2}{h}(A_{\mathrm{DMD}} - I_n)(A_{\mathrm{DMD}} + I_n)^{-1}$ for all dimensions
  $n \in \mathbb{N}$ under `IsSuitableStepsize`, full snapshot rank, and `IsUnit (dmdMatrix x + 1)`,
  alongside the 2D harmonic oscillator joint-satisfiability witness
  `Papers.arxiv_2109_06765.exact_rk_dmd_implicitMidpoint_witness_fin_two`.

---

### 6. Necessity Direction of $\dim(\mathcal{C}(F, x_0)) = N$ in Section 4

- **Source location (`arXiv:2109.06765`)**: `HeiU21-ArXiv.tex`, Section 4, lines 788–789.
- **Printed claim**: For the $2N \times 2N$ block system $F = \begin{bmatrix} 0 & 2\Delta \\ 0 & -\frac{1}{2}\Delta \end{bmatrix}$
  with $\Delta = \mathrm{diag}(0, 1, \dots, N-1)$ and $x_0 \in \mathbb{R}^{2N}$, the paper states
  that $\dim(\mathcal{C}(F, x_0)) \le N$ "with equality if and only if $x_0$ has no zero entries."
- **Note**: Because $F^{k+1} = \begin{bmatrix} 0 & -4(-\tfrac{1}{2}\Delta)^{k+1} \\ 0 & (-\tfrac{1}{2}\Delta)^{k+1} \end{bmatrix}$
  for all $k \ge 0$, the vectors $F^{k+1} x_0$ depend only on the last $N - 1$ coordinates
  $(x_0)_{N+1}, \dots, (x_0)_{2N-1}$ (using $0$-based indexing), while $x_0$ lies outside their
  $(N - 1)$-dimensional subspace $W = \{w \in \mathbb{R}^{2N} : w_N = 0 \text{ and } w_i = -4 w_{N+i}\;\forall i\}$
  whenever $(x_0)_N \ne 0$ or $x_0 \notin W$. Hence having no zero entries is sufficient
  (`Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_eq_of_forall_ne_zero`), so the
  experimental choice $x_0 = [1, \dots, 10]^\top$ indeed gives dimension $N = 5$, but equality does
  not require $(x_0)_i \ne 0$ for all $i$.
- **Counterexamples (`Papers.arxiv_2109_06765.sec4_controllability_iff_counterexample`, `Papers.arxiv_2109_06765.sec4_controllability_iff_counterexample_five` in `BlockTriangularSystem.lean`)**:
  For every $N \ge 1$, taking $x_0 = (0, \dots, 0, 1, \dots, 1)^\top \in \mathbb{R}^{2N}$ (whose first
  $N$ entries all vanish) still achieves $\dim(\mathcal{C}(F, x_0)) = N$.
- **Amended statement (`Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_eq_iff` in `BlockTriangularSystem.lean`)**:
  Proves for all $N \ge 1$ that $\dim(\mathcal{C}(F, x_0)) = N$ if and only if
  $(x_0)_{N+j} \ne 0$ for all $1 \le j < N$ and either $(x_0)_N \ne 0$ or there exists $j < N$
  with $(x_0)_j \ne -4 (x_0)_{N+j}$.

## Source & Attribution

- **Title**: *Identification of linear time-invariant systems with Dynamic Mode Decomposition*
- **Author(s)**: Jan Heiland, Benjamin Unger
- **Copyright**: Copyright © 2021 Jan Heiland, Benjamin Unger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06765 (`arXiv:2109.06765v1`, staged TeX source `HeiU21-ArXiv.tex`, submitted 2021-09-14); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2109_06765.lean` and `Papers/arxiv_2109_06765/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, translating its mathematical definitions, propositions, theorems, lemmas, corollaries, remarks, and examples into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Jan Heiland and Benjamin Unger (`arXiv:2109.06765`, `HeiU21-ArXiv.tex`, `namespace Papers.arxiv_2109_06765`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **Snapshot Matrices & Frobenius Minimum-Norm Optimality (Section 2.2)**: Real snapshot matrices $X, Z \in \mathbb{R}^{n \times m}$, the exact DMD matrix $A_{\mathrm{DMD}} = Z X^\dagger$, DMD eigenvalues and modes (Definition 2.6), and unique minimum-Frobenius-norm optimality for $\min_M \|Z - MX\|_F$.
2. **Trimmed SVD & Data-Transformation Invariance (Sections 2.2 & 3.1)**: Trimmed SVD existence on `Matrix.CompactSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), Moore–Penrose realization $A_{\mathrm{DMD}} = Z V \Sigma^{-1} U^\top$, projector invariance $(TX)^\dagger (TX) = X^\dagger X$ for $T \in \mathrm{GL}_n(\mathbb{R})$ (Proposition 3.1), invariance on $\mathrm{Im}(X)$ and global conjugation invariance for orthogonal or full-rank transformations (Theorem 3.2), the $2 \times 2$ non-invariance witness (Example 3.3), and least-squares optimality of $T A_{\mathrm{DMD}} T^{-1}$ (Remark 3.4).
3. **Linear Runge–Kutta Discretization, Inversion & Convergence (Sections 2, 2.1 & 3.3)**: Continuous-time linear IVP flow $x(t; x_0) = \exp(tF)x_0$ solving $\dot{x} = Fx$, Kronecker linear stage system and step matrix $A_h$ on canonical `ButcherTableau` carriers (`PaperLib.NumericalAnalysis.TimeIntegration.{RungeKutta,ExplicitHeun}`), well-posedness (`IsSuitableStepsize`, Assumption 2.3) and small-stepsize existence, closed forms for explicit/implicit Euler and implicit midpoint (Example 2.2), 1-stage algebraic inversion (`\eqref{eq:reverseRKs1}` and Table 1) and 2-stage Heun non-uniqueness (Example 3.12), binomial expansion and polynomial representation $A_h = q(F)$ with eigenvector and diagonalizability inheritance (Remark 2.4), convergence order (Definition 2.5), and $O(h^p)$ global error bounds instantiated on explicit Euler and Heun's method.
4. **Discrete-Time Identification & Continuous-Time Error Analysis (Sections 3.2 & 3.3)**: Realization $A_{\mathrm{DMD}} = A U U^\top$ and single-step annihilation on $\mathrm{Im}(X)^\perp$ (Proposition 3.5), full recovery $A_{\mathrm{DMD}} = A$ iff $(A, x_0)$ is controllable and $m \ge n$ (Remark 3.6), exact discrete DMD characterization on $\mathrm{Im}(U)$ (Theorem 3.7) and invariance stabilization criteria (Remark 3.8), exact-sampling continuous-time flow characterization (Corollary 3.9), full-rank matrix-exponential recovery $A_{\mathrm{DMD}} = \exp(hF)$, $O(h^p)$ Runge–Kutta DMD approximation error (Theorem 3.10), controllability transfer from $A_h$ to $F$, and 1-stage continuous-time DMD generator recovery (Lemma 3.11 and Table 1).
5. **Structured $2N$-Dimensional LTI Benchmark (Section 4 & Figure 2)**: The $2N \times 2N$ block upper-triangular generator $F = \begin{bmatrix} 0 & 2\Delta \\ 0 & -\frac{1}{2}\Delta \end{bmatrix}$ ($\Delta = \mathrm{diag}(0, \dots, N - 1)$), closed-form flow $\exp(tF)$, controllability dimension bound $\dim \mathcal{C}(F, x_0) \le N$ together with exact necessary and sufficient condition for equality, polynomial discretization bound $\dim \mathcal{C}(p(F), x_0) \le N$, Vandermonde proof that exact flow snapshots span $\mathcal{C}(F, x_0)$ with rank $N$, non-unitary invertible upper-bidiagonal transform $T$, and concrete $N = 5$, $x_0 = [1, \dots, 10]^\top$, $h = 0.1$, $m = 100$ benchmark verification showing exact recovery on $\mathcal{C}(F, x_0)$, annihilation of $\mathcal{C}(F, x_0)^\perp$ by $A_{\mathrm{DMD}}$, and nontrivial discrepancy on $\mathcal{C}(F, x_0)^\perp$ after transformation by $T$ (corresponding to Figure 2, ``, and `txz-*.tex` / `hxz-*.tex`).

Remark 2.1 in Section 2 is a narrative remark comparing finite-dimensional linear DMD approximations with infinite-dimensional Koopman operators for nonlinear systems and contains no formal claim. Six statement or formula discrepancies (together with minor proof/notation slips) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Location (`HeiU21-ArXiv.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_06765/DmdFrobenius.lean` | §2.2 (`\eqref{eq:DMDdata}`–`\eqref{eq:DMDminFrob}`, Def. 2.6 ``) | `snapshotMatrixX`, `snapshotMatrixZ`, `dmdMatrix`, `IsDmdEigenvalue`, `IsDmdMode`, `existsUnique_dmdMatrix_frobenius_min_norm` |
| `Papers/arxiv_2109_06765/TrimmedSvdInvariance.lean` | §2.2 (`\eqref{eq:moore-penrose-def-svd}`–`\eqref{eq:DMDrealization}`), §3.1 (Prop. 3.1, Thm. 3.2, Ex. 3.3, Rem. 3.4) | `IsTrimmedSVD`, `exists_isTrimmedSVD`, `IsTrimmedSVD.pinv_eq`, `pinv_mul_left_mul_eq`, `dmdMatrix_invariance_on_image`, `dmdMatrix_invariance_of_mem_unitaryGroup`, `dmdMatrix_invariance_of_rank_eq`, `dmdMatrix_example33Snapshots_ne_conj`, `isLeast_frobenius_norm_conj_dmdMatrix` |
| `Papers/arxiv_2109_06765/LinearRungeKutta.lean` | §2 (`\eqref{eq:IVP}`–`\eqref{eq:IC}`), §2.1 (`\eqref{eq:RKmethod}`–`\eqref{eq:discretizationRungeKutta}`, Assump. 2.3) | `linearFlow`, `hasDerivAt_linearFlow`, `rkStageMatrix`, `IsSuitableStepsize`, `exists_pos_isSuitableStepsize`, `rkStepMatrix`, `existsUnique_isRKInternalStages`, `isRKInternalStages_of_isStageSolution`, `explicitStep_eq_rkStepMatrix_mulVec` |
| `Papers/arxiv_2109_06765/RungeKuttaInversion.lean` | §2.1 (Ex. 2.2), §3.3 (`\eqref{eq:reverseRKs1}`, Table 1, Ex. 3.12) | `rkStepMatrix_forwardEuler`, `rkStepMatrix_oneStage`, `rkStepMatrix_backwardEuler`, `rkStepMatrix_implicitMidpoint`, `rkStepMatrix_heun`, `recover_generator_of_oneStage`, `recover_generator_implicitMidpoint`, `table1_implicitMidpoint_factor_counterexample`, `example312_heun_nonuniqueness` |
| `Papers/arxiv_2109_06765/RungeKuttaConvergence.lean` | §2.1 (Rem. 2.4 `\eqref{eq:ah-as-polynomial}`, Def. 2.5 `\eqref{eq:locerror-estimate}`, global error) | `rkStageMatrix_pow`, `exists_poly_ah_as_polynomial`, `exists_poly_rkStepMatrix_eq`, `remark24_binomial_sign_counterexample`, `rkStepMatrix_isDiagonalizable_of_isDiagonalizable`, `HasRKOrder`, `rk_global_error_bound_uniform`, `rk_global_error_bound`, `hasRKOrder_forwardEulerTableau`, `hasRKOrder_heunTableau` |
| `Papers/arxiv_2109_06765/DiscreteDmd.lean` | §3.2 (`\eqref{eqn:discreteSystem}`, Prop. 3.5, Rem. 3.6, Thm. 3.7, Rem. 3.8) | `IsDiscreteTrajectory`, `discreteTrajectory`, `dmdMatrix_eq_mul_mul_transpose_of_isTrimmedSVD`, `dmdMatrix_mulVec_eq_zero_of_orthogonal`, `dmdMatrix_eq_of_rank_eq`, `rank_snapshotMatrixX_eq_iff_controllable`, `exactDMD_one_iff_mem_range`, `exactDMD_iff_mem_range`, `range_snapshotMatrixX_invariant_of_rank_eq` |
| `Papers/arxiv_2109_06765/ContinuousDmd.lean` | §3.3 (Cor. 3.9, line 654, Thm. 3.10, line 696, Lem. 3.11, Table 1) | `exactDMD_flow_iff_of_pos`, `exactDMD_flow_iff_forall`, `cor39_zero_step_counterexample`, `dmdMatrix_linearFlow_eq_exp_of_rank_eq`, `dmd_rk_approximation_error`, `controllable_of_rk_controllable`, `exact_rk_dmd_recovery`, `exact_rk_dmd_implicitMidpoint_witness_fin_two` |
| `Papers/arxiv_2109_06765/BlockTriangularSystem.lean` | §4 (`lines 747–796`, `lines 826–837`, $F$, $\exp(tF)$, $\mathcal{C}(F, x_0)$, $\mathcal{C}(p(F), x_0)$, $T$) | `sec4Delta`, `sec4Matrix`, `exp_sec4Matrix`, `sec4ControllabilitySubspace`, `finrank_sec4ControllabilitySubspace_le`, `finrank_sec4ControllabilitySubspace_eq_iff`, `sec4_controllability_iff_counterexample`, `finrank_controllability_aeval_sec4Matrix_le`, `sec4Transform`, `isUnit_sec4Transform`, `not_mem_unitaryGroup_sec4Transform` |
| `Papers/arxiv_2109_06765/BenchmarkBridge.lean` | §4 (`lines 767–837`, Vandermonde exact-sampling span and DMD bridge) | `span_exp_sec4Matrix_eq_sec4ControllabilitySubspace`, `sec4Equiv`, `sec4MatrixFin`, `sec4_rk_controllability_dim_le`, `sec4_exact_sampling_range_eq_controllability`, `sec4_exact_sampling_rank_eq`, `sec4_exact_sampling_dmd_behavior` |
| `Papers/arxiv_2109_06765/BenchmarkExperiment.lean` | §4 (`lines 798–882`, Fig. 2 ``, $N = 5$, $h = 0.1$, $m = 100$) | `sec4ExperimentX0`, `finrank_sec4ControllabilitySubspace_experiment`, `sec4_experiment_exact_sampling_witness` |
| `Papers/arxiv_2109_06765.lean` | Paper umbrella re-exporting all 10 modules | Re-exports all modules above |
