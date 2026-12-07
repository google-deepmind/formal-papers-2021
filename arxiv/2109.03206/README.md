# Bivariate Collocation for Computing $R_{0}$ in Epidemic Models with Two Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitri Breda, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing $R_{0}$ in epidemic models with two structures* (`arXiv:2109.03206v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified during the Lean 4 formalization of Dimitri Breda, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing $R_{0}$ in epidemic models with two structures* (`arXiv:2109.03206v1`, `R02_CAMWA.tex`).

### 1. Sign of the Quadratic Error Term in Separable Bivariate Interpolation (Eq. (13), Section 4.2, line 328)

- **Compiled location**: `R02_CAMWA.tex`, Section 4.2, Eq. (13), line 328 (`arXiv:2109.03206v1`).
- **Printed statement**: For a separable function $\phi(x, y) = f(x) g(y)$, its bivariate tensor-product Lagrange interpolant $\phi_{n,m}(x, y) = p_n(x) q_m(y)$, and univariate interpolation errors $e_n(f) := f - p_n$ and $e_m(g) := g - q_m$, Eq. (13) prints:
  $$\phi - \phi_{n,m} = e_n(f) g + f e_m(g) + e_n(f) e_m(g).$$
- **Note**: Substituting $p_n = f - e_n(f)$ and $q_m = g - e_m(g)$ into $f g - p_n q_m$ gives a minus sign on the quadratic remainder term:
  $$\phi(x, y) - \phi_{n,m}(x, y) = e_n(f)(x) g(y) + f(x) e_m(g)(y) - e_n(f)(x) e_m(g)(y).$$
  The resulting triangle-inequality upper bound $|\phi - \phi_{n,m}| \le |e_n(f)||g| + |f||e_m(g)| + |e_n(f)||e_m(g)|$ has positive signs throughout, so the qualitative conclusion on line 330 (that the bivariate convergence order is governed by the smaller of the two univariate orders) remains unaffected.
- **Formalization and counterexample**:
  - Amended identity and upper bound: `Papers.arxiv_2109_03206.bivar_separable_interp_error_eq` and `Papers.arxiv_2109_03206.abs_bivar_separable_interp_error_le` in `Papers/arxiv_2109_03206/BivariateLagrange.lean`.
  - Compiling counterexample: `Papers.arxiv_2109_03206.erratum_unibi_printed_sign_counterexample` in `Papers/arxiv_2109_03206/BivariateLagrange.lean` instantiates the Chebyshev extremal grid $n = m = 1$ on $[0, 1]^2$ with smooth factors $f(x) = x^2$ and $g(y) = y^2$ evaluated at $(1/2, 1/2)$, proving that the true interpolation error equals $-3/16$ whereas the printed expression with $+$ evaluates to $-1/16 \neq -3/16$.

### 2. Direction of One-Sided Limits of $\partial_{ww}\bar s(a, w)$ in Example 7 (Section 5.4, line 654)

- **Compiled location**: `R02_CAMWA.tex`, Section 5.4, Example 7, line 654 (`arXiv:2109.03206v1`).
- **Printed statement**: Discussing the disease-free equilibrium $\bar s(a, w)$ from Eq. (17) (lines 510–515) at $\bar a = 2$, the text states that taking the second partial derivative with respect to $w$ along a line of constant $a$ at $w = e^{-a}$ *"from above we are left with $\partial_{ww}\bar s(a,w)=2e^{3a}e^{1/\bar a}e^{-1/(\bar a-a)}\neq0$, while from below it obviously vanishes."*
- **Note**: In Eq. (17), $\bar s(a, w) = \mathcal{B}(w e^a) e^a e^{1/\bar a} e^{-1/(\bar a - a)}$ for $w \le e^{-a}$ and $\bar s(a, w) = 0$ for $w \ge e^{-a}$. Consequently, the two one-sided limits are interchanged: for $w > e^{-a}$ (approaching $w = e^{-a}$ from above), $\partial_{ww}\bar s(a, w) = 0$, whereas for $w < e^{-a}$ (approaching $w = e^{-a}$ from below), $\partial_{ww}\bar s(a, w) = 2 e^{3a} e^{1/\bar a} e^{-1/(\bar a - a)} > 0$. The jump discontinuity across $w = e^{-a}$ and resulting failure of $C^2$ regularity on $[0, 1]$ hold as stated.
- **Formalization and counterexample**:
  - Repaired directional derivatives and $C^2$-failure proof: `Papers.arxiv_2109_03206.deriv_deriv_example5DFE_of_gt`, `Papers.arxiv_2109_03206.deriv_deriv_example5DFE_of_lt`, and `Papers.arxiv_2109_03206.not_contDiffOn_two_example5DFE` in `Papers/arxiv_2109_03206/AgeImmunityModel.lean`.
  - Compiling counterexample: `Papers.arxiv_2109_03206.erratum_example7_second_deriv_above_vs_below` in `Papers/arxiv_2109_03206/AgeImmunityModel.lean` evaluates the case $\bar a = 2$, $a = 1$, $w^* = e^{-1} \in (0, 1)$, proving that $\partial_{ww}\bar s(1, w) \to 0 \neq 2 e^3 e^{1/2} e^{-1}$ as $w \to (e^{-1})^+$ while $\partial_{ww}\bar s(1, w) \to 2 e^3 e^{1/2} e^{-1} > 0$ as $w \to (e^{-1})^-$.

### 3. Minor Variable-Order Notation Slips in PDE Displays (Section 5.1, line 432; Section 5.2 Eq. (14), line 444)

- **Compiled location**: `R02_CAMWA.tex`, Section 5.1 (line 432) and Section 5.2 Eq. (14) (line 444) (`arXiv:2109.03206v1`).
- **Formalization note**: Line 432 writes $-\mu(a) i(t, w, a)$ for the mortality sink $-\mu(a) i(t, a, w)$ (written $-\mu(a) v(t, a, w)$ in the linearized equation Eq. (18) on line 541), and line 444 writes $-\mu(a)\bar s(t, a, w)$ for the stationary equilibrium $-\mu(a)\bar s(a, w)$. Both equations are formalized with their intended arguments in `IsInfectedPDESolution` and `IsDiseaseFreeEquilibrium` (`Papers/arxiv_2109_03206/AgeImmunityModel.lean`).

## Source & Attribution

- **Title**: *Bivariate collocation for computing $R_{0}$ in epidemic models with two structures*
- **Author(s)**: Dimitri Breda, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, Jianhong Wu
- **Copyright**: Copyright © 2021 Dimitri Breda, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, Jianhong Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03206 (`arXiv:2109.03206v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, operator constructions, compactness and spectral-radius theorems, finite-dimensional bivariate collocation and cubature discretizations, and closed-form benchmark examples from `R02_CAMWA.tex` (`arXiv:2109.03206v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Abstract NGO framework & two-structure hyperbolic PDEs** (Section 2): bounded next-generation operator $B M^{-1}$, spectral radius $R_0 = \rho(B M^{-1})$, equivalence between $B M^{-1} \psi = \lambda \psi$ and $B \phi = \lambda M \phi$ on $\mathcal{D}(M)$, strongly continuous semigroup integral inversion $\int_0^\infty T(t) M \phi\,\mathrm{d}t = \phi$, rectangular $L^1([x_0, \bar x] \times [y_0, \bar y], \mathbb{R})$ norm bounds, and general two-structure hyperbolic PDEs (Eqs. (4)–(8)).
- **Bivariate Lagrange interpolation & Chebyshev tensor grids** (Sections 3–4): polynomial space $\Pi_{n,m}$, row-major vectorization $X_{n,m} \simeq_{\mathbb{R}} \mathbb{R}^{(n+1)(m+1)}$, tensor-product Lagrange interpolation, Kronecker differentiation-matrix identities, ascending Chebyshev extremal tensor grids with explicit $(2\pi + 6 + 3\log n)(2\pi + 6 + 3\log m)$ Lebesgue constant bounds, and separable interpolation error identities (Eq. (13)).
- **Bivariate collocation & cubature discretization** (Sections 3–4.1, Eqs. (9)–(12)): discrete operators $B_{n,m}, M_{n,m}$, equivalence with the polynomial collocation generalized eigenvalue problem, row-major matrix representations, complex generalized spectrum $R_{0,n,m}$, and Clenshaw–Curtis cubature / Lagrange differentiation-matrix operators $\tilde B_{n,m}, \tilde M_{n,m}$.
- **Analytical benchmark instances** (Section 4.2, Table 1): exact closed-form $R_0$, numerical enclosures, regularity classifications ($C^\infty$, $C^2 \setminus C^3$, $C^3 \setminus C^4$), generalized eigenpair identities, and uniqueness for Examples 1, 2, and 3.
- **Age-immunity epidemic model, compactness & spectral radius** (Section 5): nonlinear coupled age-immunity PDE system (Section 5.1), method-of-characteristics reduction and closed-form disease-free equilibria for Examples 4 and 5 (Section 5.2, Eq. (17)), variational linearization (Eq. (18)), $L^q(\mathbb{R}^n)$ translation continuity (Lemma 5.1), uniform $L^1(\mathbb{R}^2)$ translation equicontinuity (Eq. (19)) and compactness of $B M^{-1}$ (Theorem 5.2), uniqueness of the nonzero eigenpair and exact threshold $R_0 = k(\beta \bar s) > 0$ (Eqs. (20)–(21)), and closed-form / positivity analysis for Examples 6 and 7 (Section 5.4).

*Scope note*: Empirical convergence plots (`Figures 1–5`) and floating-point matrix eigenvalue approximations (`Example 7`'s numerical reference $R_0 \approx 0.111258187908847$ at $n = m = 100$) are outside the scope of symbolic proof; for Example 7 we formalize the exact analytical functional `example7R0` and prove `0 < example7R0`.

## Module Map

- [`Papers/arxiv_2109_03206/TwoStructurePDE.lean`](Papers/arxiv_2109_03206/TwoStructurePDE.lean): Abstract NGO spectral radius, eigenproblem equivalence, semigroup integral inverse, rectangular $L^1$ bounds, and two-structure hyperbolic PDEs (`Section 2`, `Footnote 7`).
- [`Papers/arxiv_2109_03206/BivariateLagrange.lean`](Papers/arxiv_2109_03206/BivariateLagrange.lean): Bivariate polynomial space $\Pi_{n,m}$, row-major vectorization, tensor-product Lagrange interpolation, Chebyshev extremal grids, and separable interpolation error (`Sections 3–4`).
- [`Papers/arxiv_2109_03206/CollocationDiscretization.lean`](Papers/arxiv_2109_03206/CollocationDiscretization.lean): Collocation operators $B_{n,m}, M_{n,m}$, polynomial-grid generalized eigenproblem equivalence, row-major matrices, $R_{0,n,m}$, and cubature-differentiation operators $\tilde B_{n,m}, \tilde M_{n,m}$ (`Sections 3–4.1`).
- [`Papers/arxiv_2109_03206/BenchmarkExamples.lean`](Papers/arxiv_2109_03206/BenchmarkExamples.lean): Closed-form analytical verification, regularity, and $R_0$ bounds for Table 1 Examples 1–3 (`Section 4.2`).
- [`Papers/arxiv_2109_03206/AgeImmunityModel.lean`](Papers/arxiv_2109_03206/AgeImmunityModel.lean): Nonlinear age-immunity PDE system, method of characteristics, explicit disease-free equilibria for Examples 4–5, second-derivative jump across $w = e^{-a}$, and linearization (`Sections 5.1–5.2`).
- [`Papers/arxiv_2109_03206/AgeImmunityNGO.lean`](Papers/arxiv_2109_03206/AgeImmunityNGO.lean): Age-immunity linearized operators, survival propagator, explicit $M^{-1}$, $L^q(\mathbb{R}^n)$ translation continuity (Lemma 5.1), uniform translation equicontinuity (Eq. (19)), and compactness of the NGO (Theorem 5.2, `Section 5.3`).
- [`Papers/arxiv_2109_03206/AgeImmunitySpectral.lean`](Papers/arxiv_2109_03206/AgeImmunitySpectral.lean): Uniqueness of the nonzero NGO eigenpair, exact threshold formula $R_0 = k(\beta \bar s) > 0$ (Eq. (21)), and Examples 6–7 (`Sections 5.3–5.4`).
- `## Formalization Notes`: Verified mathematical discrepancies in the source preprint with compiling counterexamples.
