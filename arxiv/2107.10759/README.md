# Formalization of `arXiv:2107.10759v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrei D. Polyanin and Alexei I. Zhurov, *Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs* (`arXiv:2107.10759v1`, source file `homogeneous-systems-arxiv.tex`).

All results in this formalization are proved completely without `sorry` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records mathematical discrepancies and domain/parameter clarifications between the compiled LaTeX source (`homogeneous-systems-arxiv.tex`, `arXiv:2107.10759v1`) and the Lean 4 formalization in `Papers/arxiv_2107_10759/`.

### 1. Misprinted exponents in Example 2 algebraic constraints (`homogeneous-systems-arxiv.tex`, lines 216–217)

#### Compiled source statement
In Section 2, Example 2 (`homogeneous-systems-arxiv.tex`, lines 214–219), after substituting $x_n(t) = a_n (1 + C t)^{1/(1 - M)}$ into the degree-$M$ homogeneous polynomial ODE system
$$
x'_n = \sum c_{n\mu_1\ldots\mu_N} x_1^{\mu_1}\cdots x_N^{\mu_N}, \qquad n = 1, \ldots, N,
$$
where $M = m + 1$ and $m_1 = \cdots = m_N = m$ (from System Eq. (1) and Example 1), the source prints the algebraic constraints for the constants $a_n$ as
$$
Ca_n = (1 - M) \sum_{\mu_1+\cdots+\mu_N=M} c_{n\mu_1\ldots\mu_N} a_1^{m_1}\cdots a_N^{m_N}, \qquad n = 1, \ldots, N.
$$

#### Note
The exponents on $a_1, \dots, a_N$ in the sum are printed as $m_1, \dots, m_N$ (the quasi-homogeneous system exponents, all equal to $m = M - 1$ in Examples 1–2) rather than the summation multi-index exponents $\mu_1, \dots, \mu_N$. Under the standing hypotheses of Examples 1–2 ($m_1 = \cdots = m_N = m = M - 1$, $M \ne 1$), substituting $x_l(t) = a_l (1 + Ct)^{1/(1-M)}$ yields $\prod_{l=1}^N x_l(t)^{\mu_l} = (1+Ct)^{M/(1-M)} \prod_{l=1}^N a_l^{\mu_l}$, whereas $x'_n(t) = \frac{C a_n}{1-M}(1+Ct)^{M/(1-M)}$, so the true algebraic constraints require $a_1^{\mu_1}\cdots a_N^{\mu_N}$ in place of $a_1^{m_1}\cdots a_N^{m_N}$.

#### Formalized repair and counterexample
- **Amended theorem** (`Papers/arxiv_2107_10759/PolynomialHomogeneousSystems.lean`): `polyHomogFirstOrder_power_sol_sum_iff` and `homogFirstOrderDivNat_poly_power_sol_iff` formalize the equivalence using the corrected constraints
  $$
  C a_i = (1 - M) \sum_{\mu \in \mathrm{supp}(P_i)} P_i.\mathrm{coeff}(\mu) \prod_{l} a_l^{\mu_l}.
  $$
- **Compiling counterexample** (`Papers/arxiv_2107_10759/ErrataCounterexamples.lean`): `example2_printed_constraint_counterexample` exhibits a concrete $N = 2$, degree-$M = 2$ ($m_0 = m_1 = 1$) homogeneous polynomial system
  $$
  x'_0 = x_1^2, \qquad x'_1 = 2 x_1^2,
  $$
  with $a = (1, 2)$ and $C = -4$, proving under standard Lean axioms that $x_i(t) = a_i(1 - 4t)^{-1}$ solves the ODE system on $\{t \mid 0 < 1 - 4t\}$ and satisfies the repaired constraints with exponents $\mu_l$, while the literal printed constraint with $m_0 = m_1 = 1$ fails for $i = 0$ since $C a_0 = -4 \ne -2 = (1 - 2) a_0^1 a_1^1$.

### 2. Non-degeneracy and positivity conditions for Section 3 power-law and exponential solutions (`homogeneous-systems-arxiv.tex`, lines 255–269)

In Section 3, the source states that for "arbitrary $m$ and $k$ such that $m + k - 1 \ne 0$" and "arbitrary $C$", Eq. (8) admits the power-law solution $y = A(1 + C t)^\sigma$ with $\sigma = \frac{k - 2}{m + k - 1}$ and $A = \left[\frac{C^{2-k}(\sigma - 1)}{\lambda \sigma^{k-1}}\right]^{1/(m+k-1)}$, and that for $m + k - 1 = 0$ it admits $y = B \exp(C t)$ with $\lambda = C^{2-k}$ for "arbitrary constants $B$ and $C$".

In the Lean formalization (`Papers/arxiv_2107_10759/HomogeneousSecondOrder.lean`), non-degeneracy and real-root positivity conditions are made explicit so that $A$, $y$, and $y'$ are well-defined and nonvanishing (as required by the derivative ratios in Eq. (6)):
- **Power-law family (`m + k - 1 ≠ 0`)**: excludes $k = 2$ ($\sigma = 0$), $m = -1$ ($\sigma = 1$, which forces $A = 0$), $C = 0$, and $\lambda = 0$. For real exponents (`emdenFowler_power_sol_on`, `homogSecondOrder_power_sol_on`), positivity guards $0 < C$, $0 < \sigma$, $0 < (\sigma - 1) / \lambda$, $0 < 1 + C t$, and $0 < a_i$ are imposed; for integer exponents (`emdenFowlerInt_power_sol_on`, `homogSecondOrderInt_power_sol_on`), negative $C$ and negative $\sigma$ are permitted whenever $C \ne 0$, $\sigma \ne 0$, $\lambda \ne 0$, $a_i \ne 0$, $0 < 1 + C t$, and the bracket satisfies $0 < C^{2-k}(\sigma - 1) / (\lambda \sigma^{k-1})$.
- **Exponential family (`m + k - 1 = 0`)**: requires $B \ne 0$ and $C \ne 0$ (`emdenFowlerInt_exp_sol`, `homogSecondOrderInt_exp_sol`), and $0 < B$, $0 < C$, $0 < a_i$ for real exponents (`emdenFowler_exp_sol`, `homogSecondOrder_exp_sol`).

### 3. Critical-point puncturing for derivative ratios in Eq. (6) (`homogeneous-systems-arxiv.tex`, lines 224–318)

System Eq. (6) depends on the derivative ratios $x'_2/x'_1, \dots, x'_N/x'_1$ in the arguments of $F_n$. Under the proportional ansatz $x_i(t) = a_i y(t)$ of Eq. (7), these ratios simplify to $a_i / a_0$ only where $y(t) \ne 0$ and $y'(t) \ne 0$.

- `homogSecondOrder_proportional_reduction_on_iff` and `homogSecondOrderInt_proportional_reduction_on_iff` (`Papers/arxiv_2107_10759/HomogeneousSecondOrder.lean`) are therefore stated on an open set $U$ satisfying $y(t) \ne 0$ and $y'(t) \ne 0$ (or $0 < y(t)$ and $0 < y'(t)$ for real exponents).
- In Example 3 (`homogSecondOrder_m1_k0_pos_sol_on`, `homogSecondOrder_m1_k0_neg_sol_on`) and Example 4 (`homogSecondOrder_m_neg3_k0_sol_on`, `homogSecondOrder_m_neg3_k0_rpow_sol_on`) in `Papers/arxiv_2107_10759/SecondOrderExamples.lean`, the solution domain is punctured at critical points: $\{ t \mid y(t) \ne 0 \wedge y'(t) \ne 0 \}$ in Example 3, and $\{ t \mid 0 < C_1 t^2 + C_2 t + C_3 \wedge 2 C_1 t + C_2 \ne 0 \}$ in Example 4 (excising $2 C_1 t + C_2 = 0$, where $y'(t) = 0$).

## Source & Attribution

- **Title**: *Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs*
- **Author(s)**: Andrei D. Polyanin, Alexei I. Zhurov
- **Copyright**: Copyright © 2021 Andrei D. Polyanin, Alexei I. Zhurov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10759 (`arXiv:2107.10759v1`); arXiv nlin.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Faithfulness

The formalization covers every mathematical system, scaling transformation, reduction, exact solution formula, and numbered example in Sections 2 and 3 of `arXiv:2107.10759v1`, indexing $N = n + 1$ unknowns $x_0, \dots, x_n$ via `Fin (n + 1)` under `namespace Papers.arxiv_2107_10759`:

- **Section 2 — Quasi-homogeneous and homogeneous first-order systems**:
  - Quasi-homogeneous system Eq. (1), scaling symmetry $t = \Lambda^{-m_0} \bar{t}$, $x_i = \Lambda^{m_0/m_i} \bar{x}_i$, exact power-law solutions Eqs. (2)–(3), and integral-curve equivalence with Mathlib's `IsIntegralCurveOn`.
  - Example 1: homogeneous specialization Eq. (4) (`m ≠ 0` power-law solutions for both real and integer exponents, and the `m = 0` exponential solution).
  - Example 2: factored homogeneous form Eq. (5), polynomial lifting via `TauCeti.dehomogenize` from `TauCeti.RingTheory.MvPolynomial.Dehomogenization`, and power-law solutions (`M ≠ 1`) with the algebraic constraints corrected to use summation exponents $\mu_l$ (see `## Formalization Notes`).
- **Section 3 — Homogeneous second-order systems**:
  - Homogeneous second-order system Eq. (6), proportional ansatz Eq. (7) reducing the system to the scalar ODE Eq. (8) $y'' = \lambda y^m (y')^k$, and both general exact solution families: the power-law family for $m + k - 1 \ne 0$ and the exponential family for $m + k - 1 = 0$ (stated for both real exponents via `Real.rpow` on positive states and integer exponents via `zpow` on nonzero states).
  - Example 3 (`m = 1, k = 0`): hyperbolic/exponential solutions Eq. (9) for $\lambda = \beta^2 > 0$ and trigonometric solutions Eq. (9) for $\lambda = -\beta^2 < 0$, together with nonemptiness of the nonvanishing domain `{ t | y t ≠ 0 ∧ deriv y t ≠ 0 }`.
  - Example 4 (`m = -3, k = 0`): quadratic square-root solutions $x_i(t) = a_i (C_1 t^2 + C_2 t + C_3)^{1/2}$ with $\lambda = C_1 C_3 - \frac{1}{4} C_2^2$.
  - Concrete $N = 2$ non-degenerate witness theorems confirming joint satisfiability of the main hypothesis bundles.

Note: Section 3 includes a one-sentence prose remark (`homogeneous-systems-arxiv.tex`, lines 252–253) noting without stating a formula that the scalar ODE Eq. (8) can be solved implicitly; all explicit solution families and examples stated in the paper are formalized.

## Module Map

- `Papers/arxiv_2107_10759.lean`: Root module exporting all five submodules.
- `Papers/arxiv_2107_10759/QuasiHomogeneousFirstOrder.lean`: System Eq. (1), `IsIntegralCurveOn` bridges, scaling invariance, power-law exact solutions Eqs. (2)–(3), and Example 1 (`m ≠ 0` and `m = 0`).
- `Papers/arxiv_2107_10759/PolynomialHomogeneousSystems.lean`: Example 2 system Eq. (5), `TauCeti.dehomogenize` polynomial homogenization, degree/coefficient correspondences, and repaired power-law algebraic constraints.
- `Papers/arxiv_2107_10759/HomogeneousSecondOrder.lean`: System Eq. (6), proportional reduction Eqs. (7)–(8), and power-law / exponential exact solutions (real and integer exponents).
- `Papers/arxiv_2107_10759/SecondOrderExamples.lean`: Example 3 (`m = 1, k = 0`), Example 4 (`m = -3, k = 0`), and $N = 2$ non-vacuity benchmarks.
- `Papers/arxiv_2107_10759/ErrataCounterexamples.lean`: Concrete counterexample (`example2_printed_constraint_counterexample`) refuting the misprinted exponents in Example 2.
