# Formalization of `arXiv:2111.12826v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the paper:

> **Numerical solution of a nonlinear functional integro-differential equation**
> Dang Quang A, Pham Huy Dien, Dang Quang Long (`arXiv:2111.12826v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `ADL2Archive.tex` (`arXiv:2111.12826v1`, *Numerical solution of a nonlinear functional integro-differential equation* by Dang Quang A, Pham Huy Dien, and Dang Quang Long), together with formal counterexamples and repairs verified in Lean 4 under `namespace Papers.arxiv_2111_12826`.

---

### 1. Sign Typo in the Green's Function Formula Eq. (5)

- **Compiled location**: `ADL2Archive.tex`, Section 2, Eq. (5) (lines 182–188) and line 189.
- **Printed statement**:
  $$G(x, s) = \frac{1}{6}\begin{cases} s(x - 1)(x^2 - x + s^2), & 0 \le s \le x \le 1, \\ x(s - 1)(s^2 - s + x^2), & 0 \le x \le s \le 1. \end{cases}$$
- **Note**:
  1. For $x, s \in (0, 1)$, the printed formula takes negative values near $(x, s) = (3/4, 3/4)$ because $x^2 - x + s^2 = 3/8 > 0$ while $s(x - 1) = -3/16 < 0$. Specifically, $G_{\text{lit}}(3/4, 3/4) = -3/256 < 0$, contradicting the paper's immediately following assertion $G(x, s) \ge 0$ for all $(x, s) \in [0, 1] \times [0, 1]$ (`ADL2Archive.tex`, line 189).
  2. Integrating $G_{\text{lit}}(x, s) \cdot 1$ over $s \in [0, 1]$ yields $(5x^4 - 6x^3 + x)/72$, whose fourth derivative is $5/3 \ne 1$, so $u(x) = \int_0^1 G_{\text{lit}}(x, s)\psi(s)\,ds$ does not satisfy $u^{(4)} = \psi$.
- **Formal counterexamples**:
  - `Papers.arxiv_2111_12826.literalNavierGreen_three_quarters_neg` (`Papers/arxiv_2111_12826/NavierGreen.lean`): proves `literalNavierGreen (3 / 4) (3 / 4) = -(3 / 256) < 0`.
  - `Papers.arxiv_2111_12826.not_isLinearNavierSolution_literalNavierGreen_one` (`Papers/arxiv_2111_12826/NavierGreen.lean`): proves that $x \mapsto \int_0^1 G_{\text{lit}}(x, s)\,ds$ is not a solution of $u^{(4)} = 1$ with homogeneous Navier boundary conditions.
- **Formalization**: Replace the linear coefficient $-1$ with $-2$ in both branches:
  $$G(x, s) = \frac{1}{6}\begin{cases} s(x - 1)(x^2 - 2x + s^2), & 0 \le s \le x \le 1, \\ x(s - 1)(s^2 - 2s + x^2), & 0 \le x \le s \le 1. \end{cases}$$
  Formalized as `Papers.arxiv_2111_12826.navierGreen`, which is symmetric, strictly positive on $(0, 1)^2$ (`navierGreen_pos`), has maximum $L^1$-row norm $M_0 = 5/384$ (`navierGreenMaxNorm_eq`), and solves $u^{(4)} = \psi$ with homogeneous Navier boundary conditions (`isLinearNavierSolution_navierGreenOp`).

---

### 2. Two-Point Lipschitz Quantifier and Domain Index Shift in Theorems 2.2–2.3 (Eq. (11))

- **Compiled location**: `ADL2Archive.tex`, Section 2, definition of $\mathcal{D}_M$ (Eq. (10), lines 221–226), Theorem 2.2 (lines 232–241; condition `(ii)` at line 237; proof at lines 243–257), definition of $\mathcal{D}_M^+$ (Eq. (11), lines 261–266), and Theorem 2.3 (lines 270–275).
- **Printed statements**:
  1. Condition `(ii)` of Theorem 2.2 (`ADL2Archive.tex`, line 237) states:
     $$|f(x_2, u_2, y_2, v_2, z_2) - f(x_1, u_1, y_1, v_1, z_1)| \le L_0|u_2 - u_1| + L_1|y_2 - y_1| + L_2|v_2 - v_1| + |L_3|z_2 - z_1|, \quad \forall (x_i, u_i, y_i, v_i, z_i) \in \mathcal{D}_M, \; i = 1, 2,$$
     evaluating the difference at two distinct points $x_1, x_2 \in [0, 1]$ without an $|x_2 - x_1|$ Lipschitz term (and printing `|L_3`). Even when $f$ is smooth (as in Examples 1 and 2, where $f$ contains $\pi^4 \sin(\pi x)$ and $\pi^2 \sin(\pi x)$), $f$ depends nontrivially on $x$, so the inequality cannot hold for arbitrary $x_1 \ne x_2$. In the contraction proof (`ADL2Archive.tex`, lines 253–256), $f$ is only compared at a common point $x \in [0, 1]$ (`|(A \psi_2)(x) - (A \psi_1)(x)|`).
  2. Eq. (11) (`ADL2Archive.tex`, lines 261–266) defines $\mathcal{D}_M^+$ using $K_1, K_2$ (`|v| \le M_0 K_1 M, |z| \le M_0 K_2 M`) instead of $K_0, K_1$ as in $\mathcal{D}_M$ (Eq. (10), lines 221–226). When $k_1 = k_2 = 0$ while $k_0 = 1$, the literal domain forces $v = 0$ on $\mathcal{D}_M^+$, allowing $f(x, u, y, v, z) = 1 + 240v$ to satisfy $0 \le f \le 1$ on $\mathcal{D}_1^+$ while the unique classical solution has $u(1/2) = -5/384 < 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2111_12826.example1F_not_twoPointX_lipschitz` and `Papers.arxiv_2111_12826.example2F_not_twoPointX_lipschitz` (`Papers/arxiv_2111_12826/Examples.lean`): prove that Examples 1 and 2 violate the two-point $(x_1, x_2)$ inequality for any $L_0, L_1, L_2, L_3 \ge 0$.
  - `Papers.arxiv_2111_12826.literalPosDomainDM_counterexample` (`Papers/arxiv_2111_12826/ExistencePositivity.lean`): proves that every hypothesis of Theorem 2.3 holds on the index-shifted domain `literalPosDomainDM k₁ k₂ 1` with $k_0 = 1$, $k_1 = k_2 = 0$, $M = 1$, $q = 0 < 1$, yet no nonnegative classical solution exists (`not_exists_nonneg_isFIDESolution_of_literalPosDomainDM`).
- **Formalization**: State the Lipschitz condition of Theorem 2.2 at a common $x \in [0, 1]$ for $(x, u_1, y_1, v_1, z_1), (x, u_2, y_2, v_2, z_2) \in \mathcal{D}_M$, and define $\mathcal{D}_M^+$ using $K_0$ and $K_1$ (`posDomainDM k₀ k₁ M`).

---

### 3. Rounded Lipschitz Constant $L_2$ in Example 1

- **Compiled location**: `ADL2Archive.tex`, Section 4, Example 1 (lines 523–540).
- **Note**: In Example 1, the nonlinear term contains $-\frac{8}{3\pi} v$, whose exact Lipschitz constant with respect to $v$ is $8/(3\pi) \approx 0.848826$. The paper prints the four-decimal rounded value $L_2 = 0.8488 < 8/(3\pi)$. The Lean formalization (`Papers/arxiv_2111_12826/Examples.lean`) uses the exact bound $L_2 = 8/(3\pi)$, under which the contraction condition $q < 1$ of Theorem 2.2 holds rigorously.

## Source & Attribution

- **Title**: *Numerical solution of a nonlinear functional integro-differential equation*
- **Author(s)**: Dang Quang A, Pham Huy Dien, Dang Quang Long
- **Copyright**: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12826 (`arXiv:2111.12826`, version `arXiv:2111.12826v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The formalization covers all definitions, constructions, lemmas, propositions, theorems, remarks, and analytical examples in `ADL2Archive.tex` (`arXiv:2111.12826v1`, lines 1–758 up to `\end{document}`):

- **Green's function & Navier boundary value problem (`NavierGreen.lean`)**: explicit piecewise-polynomial Green's function $G(x, s)$ for $u^{(4)} = \psi$ on $[0, 1]$ with $u(0) = u(1) = u''(0) = u''(1) = 0$, supremum-norm bound $M_0 = \max_{0 \le x \le 1} \int_0^1 |G(x, s)|\,ds = 5/384$, strict positivity $G(x, s) > 0$ on $(0, 1)^2$, $C^4([0, 1])$ and $C^6([0, 1])$ regularity of $\int_0^1 G(x, s)\psi(s)\,ds$, and reduction of non-homogeneous Navier boundary conditions $u(0) = c_1$, $u(1) = c_2$, $u''(0) = c_3$, $u''(1) = c_4$ via the cubic polynomial $p(x)$.
- **Existence, uniqueness, and positivity (`ExistencePositivity.lean`)**: equivalence of the nonlinear fourth-order functional integro-differential boundary value problem (1) with the fixed-point equation $\psi = A\psi$ in $C([0, 1])$ (Lemma 2.1), Banach contraction existence and uniqueness on $\mathcal{D}_M$ (Theorem 2.2), and existence and uniqueness of positive solutions on $\mathcal{D}_M^+$ (Theorem 2.3).
- **Quadrature & regularity propagation (`QuadratureRegularity.lean`)**: compound trapezoidal quadrature on the uniform grid $\bar{\omega}_h = \{x_i = i/N : i = 0, \dots, N\}$, uniform $O(h^2)$ error bounds for Green and Fredholm integrals (Proposition 3.3), and $C^2([0, 1])$ regularity propagation under the nonlinear operator $A$.
- **Continuous and discrete iterative methods (`IterativeConvergence.lean`)**: continuous successive approximations (12)–(14), geometric convergence $\|u_m - u\| \le M_0 p_m d$ (Theorem 3.1), $C^2$/$C^6$ smoothness along the continuous iterates (Proposition 3.2), discrete schemes (16)–(18) and Remark 1 (Eq. (21)), $O(h^2)$ grid discretization bounds (Proposition 3.4), and total error bound $\|U_m - u\|_{\bar{\omega}_h} \le M_0 p_m d + O(h^2)$ (Theorem 3.5).
- **Section 4 examples (`Examples.lean`)**: exact analytical verification of Examples 1–4, including exact solutions in Examples 1 and 3, existence and uniqueness of a positive solution in Example 2, and well-definedness of all continuous iterates in Example 4 despite the $1/\sqrt{x}$ singularity at $x = 0$.

Numerical floating-point simulation tables (`Table 1`, `Table 2`, `Table 3`) and plotted curves (`Figure 1`, `Figure 2`) are empirical outputs of running the discrete algorithm rather than mathematical theorems; all mathematical assertions associated with Examples 1–4 are formalized. All declarations live in `namespace Papers.arxiv_2111_12826` and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Role | Key Declarations (`Papers.arxiv_2111_12826.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_12826.lean` | Root umbrella module | Re-exports all five submodules |
| `Papers/arxiv_2111_12826/NavierGreen.lean` | Green's function $G(x, s)$, $M_0 = 5/384$, regularity, non-homogeneous BCs | `navierGreen`, `navierGreenMaxNorm`, `navierGreenOp`, `IsLinearNavierSolution`, `isLinearNavierSolution_navierGreenOp`, `contDiffOn_six_navierGreenOp`, `navierGreen_pos`, `navierBoundaryPoly`, `isInhomLinearNavierSolution_navierGreenOp_add_poly` |
| `Papers/arxiv_2111_12826/ExistencePositivity.lean` | Fixed-point reduction, Theorem 2.2, Theorem 2.3 | `fredholmOp`, `functionalFredholmOp`, `kernelMaxNorm`, `fideOperator`, `IsFIDESolution`, `eqOn_fideOperator_of_isFIDESolution`, `domainDM`, `posDomainDM`, `fide_existence_uniqueness`, `fide_positivity_existence_uniqueness` |
| `Papers/arxiv_2111_12826/QuadratureRegularity.lean` | Compound trapezoidal quadrature, Proposition 3.3, $C^2$ operator regularity | `gridNode`, `trapWeight`, `trapQuad`, `abs_integral_sub_trapQuad_le`, `abs_navierGreenOp_sub_trapQuad_le`, `proposition2_trapQuad_error`, `abs_fredholmOp_sub_trapQuad_le`, `contDiffOn_two_fideOperator` |
| `Papers/arxiv_2111_12826/IterativeConvergence.lean` | Continuous/discrete iterations, Theorem 3.1, Proposition 3.2, Remark 1, Proposition 3.4, Theorem 3.5 | `contIterPsi`, `contIterU`, `contIter_convergence`, `proposition1_contIter_smoothness`, `discIterPsi`, `discIterU`, `discIterInhomPsi`, `discIterInhomPsi_zero_bc`, `proposition3_discrete_error`, `theorem4_total_discrete_error` |
| `Papers/arxiv_2111_12826/Examples.lean` | Section 4 Examples 1–4 and sharp counterexamples | `isFIDESolution_example1ExactSol`, `example1_hypotheses_satisfied`, `example1_unique_solution`, `example2_exists_unique_positive_solution`, `isInhomFIDESolution_example3ExactSol`, `example4_iterative_well_defined` |

## Source-to-Lean Fidelity Summary

| Source Item (`ADL2Archive.tex`, `arXiv:2111.12826v1`) | Formalized Statement (`Papers.arxiv_2111_12826.*`) | Carriers | Binders | Hypotheses | Conclusion | Proof |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Green's function Eq. (5) & $M_0 = 5/384$ (Eqs. (8)–(9)) | `navierGreen`, `navierGreenMaxNorm`, `navierGreenMaxNorm_eq`, `isLinearNavierSolution_navierGreenOp` | `ℝ`, `Icc 0 1`, `ContDiffOn ℝ 4` | Exact (`x s : ℝ`, `ψ : ℝ → ℝ`) | `ContinuousOn ψ (Icc 0 1)` | Exact $C^4$ BVP solution & $\max_x \int_0^1 \|G(x, s)\|\,ds = 5/384$ (with sign repair in Eq. (5); see `## Formalization Notes`) | Complete |
| Lemma 2.1 (Eq. (7), Eqs. (6)–(9)) | `isFIDESolution_navierGreenOp_of_fixedPoint`, `eqOn_fideOperator_of_isFIDESolution` | `ℝ`, `Icc 0 1`, `ContDiffOn ℝ 4` | Exact (`f`, `k₀`, `k₁`, `φ`, `u`, `ψ`) | `MapsTo φ (Icc 0 1) (Icc 0 1)`, `ContinuousOn` | Exact equivalence $u^{(4)} = f(\dots) \iff \psi = A\psi$ | Complete |
| Theorem 2.2 | `exists_unique_fixedPoint_fideOperator`, `fide_existence_uniqueness` | `ℝ`, `C(Icc 0 1, ℝ)`, `domainDM` | Exact (`f`, `k₀`, `k₁`, `φ`, `M`, `L₀..L₃`) | Exact (`\|f\| \le M`, two-point Lipschitz in `(u, y, v, z)`, `q < 1`) | Unique $u \in C^4[0, 1]$ with $\|u(x)\| \le M_0 M$ | Complete |
| Theorem 2.3 | `exists_unique_nonneg_fixedPoint_fideOperator`, `fide_positivity_existence_uniqueness` | `ℝ`, `C(Icc 0 1, ℝ)`, `posDomainDM` | Exact (`f`, `k₀`, `k₁`, `φ`, `M`, `L₀..L₃`) | Exact ($0 \le f \le M$ on $\mathcal{D}_M^+$, $f(x,0,0,0,0) \not\equiv 0$, $q < 1$) | Unique nontrivial nonnegative $u \ge 0$ with $0 \le u(x) \le M_0 M$ | Complete |
| Continuous iteration (12)–(14) & Theorem 3.1 | `contIterPsi`, `contIterU`, `abs_contIterPsi_sub_fixedPoint_le`, `contIter_convergence` | `ℝ`, `Icc 0 1`, `ℕ` | Exact (`f`, `k₀`, `k₁`, `φ`, `u`, `m`) | Same as Theorem 2.2 | $\|u_m(x) - u(x)\| \le M_0 p_m d$ for all $x \in [0, 1]$ | Complete |
| Discrete iteration (16)–(18) & Remark 1 (Eq. (21)) | `discIterPsi`, `discIterU`, `discIterInhomPsi`, `discIterInhomPsi_zero_bc` | `Fin (N + 1) → ℝ`, `ℕ` | Exact (`f`, `k₀`, `k₁`, `φ`, `c₁..c₄`, `N`, `m`) | Grid step $h = 1/N$ | Exact discrete recurrence & reduction to homogeneous scheme when $c_i = 0$ | Complete |
| Proposition 3.2 | `proposition1_contIter_smoothness` | `ContDiffOn ℝ 2`, `ContDiffOn ℝ 6` | Exact (`f`, `k₀`, `k₁`, `φ`, `M`, `U`, `m`) | $f \in C^2(U)$ on neighborhood of $\mathcal{D}_M$, $k_0, k_1, \varphi \in C^2$, $\|f\| \le M$ | $\psi_m, y_m, v_m, z_m \in C^2[0, 1]$ and $u_m \in C^6[0, 1]$ | Complete |
| Proposition 3.3 (Eq. (22)) | `abs_navierGreenOp_sub_trapQuad_le`, `proposition2_trapQuad_error` | `Fin (N + 1)`, `ContDiffOn ℝ 2` | Exact (`ψ`, `φ`, `N`, `i`) | $\psi \in C^2[0, 1]$, $\varphi : [0, 1] \to [0, 1]$ | Uniform $O(h^2)$ quadrature error for $G(x_i, \cdot)\psi$ and $G(\varphi(x_i), \cdot)\psi$ | Complete |
| Proposition 3.4 (Eqs. (23)–(24)) | `proposition3_discrete_error` | `Fin (N + 1) → ℝ`, `ContDiffOn ℝ 2` | Exact (`f`, `k₀`, `k₁`, `φ`, `M`, `U`, `m`) | Assumptions of Proposition 3.2 (`IsOpen U`) | $\|\Psi_m - \psi_m\|, \|U_m - u_m\|, \|Y_m - y_m\|, \|V_m - v_m\|, \|Z_m - z_m\| = O(h^2)$ | Complete |
| Theorem 3.5 (Eq. (28)) | `theorem4_total_discrete_error` | `Fin (N + 1) → ℝ`, `ContDiffOn ℝ 2` | Exact (`f`, `k₀`, `k₁`, `φ`, `u`, `M`, `U`, `m`) | Combined assumptions of Theorem 2.2 and Proposition 3.2 | $\|U_m - u\|_{\bar{\omega}_h} \le M_0 p_m d + O(h^2)$ | Complete |
| Section 4 Examples 1–4 | `isFIDESolution_example1ExactSol`, `example1_unique_solution`, `example2_exists_unique_positive_solution`, `isInhomFIDESolution_example3ExactSol`, `example4_iterative_well_defined` | `ℝ`, `Icc 0 1`, `ContDiffOn ℝ 4` | Exact problem data for Examples 1–4 | Explicit bounds verified in Lean (`M = 105`, `M = 12.5`, exact solutions) | Exact solutions in Examples 1 & 3, unique positive solution in Example 2, well-defined iterates in Example 4 | Complete |
