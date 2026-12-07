# Dual Approach as Empirical Reliability for Fractional Differential Equations (`arXiv:2112.09258v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical formulations, analytical representations, quadrature limits, higher-order finite-difference error bounds, dual-approach consistency framework, and exact-solution examples in Pavel B. Dubovski and Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional Differential Equations* (`arXiv:2112.09258v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `Dubovski-Slepoi.Reliability_-_Copy.tex` of Pavel B. Dubovski and Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional Differential Equations* (`arXiv:2112.09258v1`, published in *Journal of Physics: Conference Series* **2099** (2021), 012004).

### 1. Omitted Initial-Jet Boundary Term in Equation (9) (Line 178)

- **Source statement**: In Section 3, Equation (7) (lines 162–166) expresses the Caputo derivative via integration by parts as
  $$D^\alpha f(t) = \frac{1}{\Gamma(n+1-\alpha)}\left(f^{(n)}(0) t^{n-\alpha} + \int_0^t (t-x)^{n-\alpha} f^{(n+1)}(x)\,dx\right).$$
  Equation (8) (line 171) approximates the integral term $\int_0^t (t-x)^{n-\alpha} f^{(n+1)}(x)\,dx$ by the trapezoidal sum
  $$T_m(f) := \frac{h}{2}\left[t^{n-\alpha} f^{(n+1)}(0) + 2 \sum_{j=1}^{k} (t - x_j)^{n-\alpha} f^{(n+1)}(x_j)\right] \quad (x_k = t - h).$$
  However, Equation (9) (line 178) writes
  $$D^\alpha f(t) = \frac{1}{\Gamma(n+1-\alpha)} \lim_{h \to 0} \frac{h}{2}\left[t^{n-\alpha} f^{(n+1)}(0) + 2 \sum_{j=1}^{k} (t - x_j)^{n-\alpha} f^{(n+1)}(x_j)\right],$$
  omitting the boundary term $f^{(n)}(0) t^{n-\alpha}$ from Equation (7).
- **Counterexample**: Take $f(x) = x$, $\alpha = 1/2$ ($n = 1$), and $t = 1$. Since $f'(0) = 1$ and $f'' \equiv 0$, the expression in Equation (9) evaluates to $0$ for every step size $h = 1/m$ ($m \ge 1$), whereas $D^{1/2}(\mathrm{id})(1) = \frac{2}{\sqrt{\pi}} \ne 0$.
- **Formalization resolution**: In `Papers/arxiv_2112_09258/RepresentationsAndQuadrature.lean`, `ibpCaputoApprox` includes the boundary term $f^{(n)}(0) t^{n-\alpha}$ from Equation (7), `tendsto_ibpCaputoApprox` proves convergence to `caputoDerivPaper α f t` as $m \to \infty$, `ibpCaputoApprox_eq_zero_boundary` recovers Equation (9) verbatim when $f^{(n)}(0) = 0$, and `ibpCaputoApprox_missing_boundary_counterexample` formalizes the counterexample above.

### 2. Boundary Evaluation at $x = 0$ in Equation (16) (Line 275)

- **Source statement**: In Section 5, Equation (16) (line 275) states that
  $$D^{0.5} u(x) - u(x) + x^{0.5} - \frac{\sqrt{\pi}}{2} = 0$$
  has exact solution $u(x) = x^{0.5}$.
- **Counterexample**: At the initial point $x = 0$, the left-sided Caputo derivative definition Equation (1) (line 82) integrates over $[0, 0]$ and gives $D^{0.5}(x^{0.5})(0) = 0$ (moreover, $u(x) = x^{0.5}$ has singular derivative $\frac{1}{2} x^{-1/2}$ at $x = 0$), so at $x = 0$ the left-hand side of Equation (16) evaluates to $0 - 0 + 0 - \frac{\sqrt{\pi}}{2} = -\frac{\sqrt{\pi}}{2} \ne 0$. The identity holds strictly on the open half-line $x \in (0, \infty)$.
- **Formalization resolution**: In `Papers/arxiv_2112_09258/Examples.lean`, `isSolution_eq5_1b` proves that $u(x) = x^{1/2}$ solves Equation (16) on `Set.Ioi 0`, while `not_isSolution_eq5_1b_at_zero` proves that it does not satisfy the pointwise equation on `Set.Ici 0`.

### 3. Integer-Order Boundary Case in Equation (13) (Line 232) and Typographical Notes

- **Integer-order boundary in Equation (13)**: In Section 4.3, Equation (13) (line 232) writes $D^\alpha f(x) = \sum_{k > \alpha} \frac{f^{(k)}(0) x^{k - \alpha}}{\Gamma(k + 1 - \alpha)}$. When $\alpha = n - 1$ is an integer (permitted by $n - 1 \le \alpha < n$ in Equation (1)), the index condition $k > n - 1$ coincides with $k \ge n$, whereas for non-integer $n - 1 < \alpha < n$ it is equivalent to $k \ge n$. `caputoDerivPaper_eq_tsum` in `Papers/arxiv_2112_09258/RepresentationsAndQuadrature.lean` indexes the series over $j \ge 0$ with $k = n + j \ge n$, covering the full band $n - 1 \le \alpha < n$.
- **Minor typographical notes in the compiled source**:
  1. In Equation (2) (line 96), the summation index is printed as `\sum_{k=i}^{n} K_i(u,x) D^{\alpha_i} u(x) + f(x) = g(u(x))` instead of `\sum_{i=1}^{n} K_i(u(x), x) D^{\alpha_i} u(x) + f(x) = g(u(x))` (as written at line 104).
  2. In Equation (3) (line 118), the second equality omits the leading minus sign (`= \frac{1}{b+1} \cdot \frac{1}{(t-x)^{\alpha-n+1}} dx`), whereas Equation (4) (line 126) restores the minus sign before swapping the integration limits.
  3. In Section 4.1 step 3 (line 198), the coefficient arguments are written in swapped order $K_i(x_k, u_k)$ compared with $K_i(u(x), x)$ in Equation (2) (line 96).
  4. In Section 6 (line 360), the inline prose values for $D^{0.3}(-x^2)$, $D^{0.7}(-x^2)$, and $D^{0.9}(-x^2)$ omit the Gamma denominators $\Gamma(0.7)$, $\Gamma(0.3)$, and $\Gamma(0.1)$, which are properly included in Equation (20) (lines 363–365) and verified in `isSolution_example6_1a`.

## Source & Attribution

- **Title**: *Dual Approach as Empirical Reliability for Fractional Differential Equations*
- **Author(s)**: P. B. Dubovski, J. A. Slepoi
- **Copyright**: Copyright © 2021 P. B. Dubovski, J. A. Slepoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09258 (`arXiv:2112.09258v1`); DOI: https://doi.org/10.1088/174206596/2099/1/012004; Journal of Physics: Conference Series v.2099 (2021), 012004
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, integral transformations, quadrature approximations and convergence theorems, finite-difference stencils and Peano-kernel truncation error bounds, discrete dual-scheme consistency theorems, and exact-solution benchmarks across Sections 1–6 of `arXiv:2112.09258v1`. Floating-point numerical plots and empirical tables (Table 1 and Figures 1–5) are outside the symbolic mathematical scope, while every underlying equation and exact analytical solution is formalized and proved.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_09258.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2112_09258`. |
| `Papers/arxiv_2112_09258/Defs.lean` | Sections 1 & 4.3 | `caputoOrderCeiling`, `caputoDerivPaper`, `caputoDerivPaper_eq_mainFD`, `tendsto_caputoDerivPaper_sub_nhdsGT_zero`, `quasilinearCaputoLHS`, `quasilinearCaputoResidual`, `IsQuasilinearCaputoSolutionOn`. |
| `Papers/arxiv_2112_09258/RepresentationsAndQuadrature.lean` | Sections 2, 3 & 4.3 | `substExponentParam`, `caputoDerivPaper_eq_noSingForm`, `substCaputoApprox`, `tendsto_substCaputoApprox`, `caputoDerivPaper_eq_ibp`, `ibpIntegralTrapApprox`, `ibpCaputoApprox`, `tendsto_ibpCaputoApprox`, `caputoDerivPaper_eq_tsum`. |
| `Papers/arxiv_2112_09258/FiniteDifferenceStencils.lean` | Sections 4.1–4.2 | `forwardDiff1ThreePt`, `centralDiff1FivePt`, `backwardDiff1ThreePt`, `forwardDiff2FourPt`, `centralDiff2FivePt`, `backwardDiff2FourPt`, reflection/step-reversal dualities, and exact polynomial reproduction. |
| `Papers/arxiv_2112_09258/FiniteDifferenceBounds.lean` | Sections 4.1–4.2 | Sharp Peano-kernel truncation bounds (`1/3`, `1/30`, `11/12`, `1/90`), `Asymptotics.IsBigO` consistency as $h \to 0^+$, and monomial saturation identities. |
| `Papers/arxiv_2112_09258/DualMethodSchemes.lean` | Sections 1, 4.1–4.2 & 5 | Composite grid operators (`discreteFirstDerivSubst`, `discreteSecondDerivByParts`), discrete Caputo operators, discrete quasilinear residuals, and `IsDualReliableOnGrid`. |
| `Papers/arxiv_2112_09258/DualMethodConsistency.lean` | Sections 1, 4.1–4.2 & 5 | $O(h^2)$ stencil-perturbation estimates, endpoint convergence (`tendsto_discreteCaputoSubstFirstOrder_endpoint`, `tendsto_discreteCaputoByPartsFirstOrder_endpoint`), and `isDualReliableOnGrid_of_smooth_solution`. |
| `Papers/arxiv_2112_09258/Examples.lean` | Sections 5 & 6 | All linear equations (Eqs. (14)–(18)) and quasilinear/semilinear equations (Eqs. (19)–(24)) with proofs of all exact analytic solutions. |

Supporting general fractional-calculus theorems are contributed in `PaperLib/Analysis/FractionalCalculus/CaputoRepresentations.lean` (`MeasureTheory.caputoDerivOrder_eq_power_subst`, `MeasureTheory.caputoDerivOrder_eq_ibp`, `MeasureTheory.caputoDerivOrder_sub_rpow`, `MeasureTheory.caputoDerivOrder_eq_tsum_of_hasFPowerSeriesOnBall`).
