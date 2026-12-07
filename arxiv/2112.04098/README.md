# On the anti-quasi-steady-state conditions of enzyme kinetics (`arXiv:2112.04098v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, *On the anti-quasi-steady-state conditions of enzyme kinetics*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2112.04098v3`) were identified during formalization, verified via compiling counterexamples, and repaired in the formal development:

1. **Calder--Siegel reduced differential equation (`main.tex`, Section 4, eq. (19))**:
   - **Printed statement**: The reduced substrate equation along $c = \sigma(s) = \frac{\alpha e_0 s}{e_0 + \alpha s}$ is printed as $\dot{s} -\frac{e_0 s}{e_0 + \alpha s} \cdot (k_1 e_0 + k_{-1} \alpha)$ (omitting the equality sign and writing $+ k_{-1}\alpha$ instead of $- k_{-1}\alpha$), and the preceding line writes $\sigma'(s) = \alpha$ instead of $\sigma'(0) = \alpha$.
   - **Mathematical correction**: Substituting $c = \sigma(s)$ into $\dot{s} = -k_1 e_0 s + (k_1 s + k_{-1}) c$ yields
     $$\dot{s} = -\frac{e_0 s}{e_0 + \alpha s}(k_1 e_0 - k_{-1} \alpha) = \frac{\lambda_1 e_0 s}{e_0 + \alpha s},$$
     whose derivative at $s = 0$ is $\lambda_1 < 0$.
   - **Formalization**: Proved in `mmDrift_fst_calderSiegelSigma` and `hasDerivAt_calderSiegelReducedDrift_zero` (`LocalTangency.lean`), with a counterexample to the printed sign at $(k_1, k_{-1}, k_2, e_0, s) = (1, 1, 1, 1, 1)$ in `erratum_calderSiegelReducedDrift_counterexample` (`AppendixSharpEstimates.lean`).

2. **Omitted factor $1/2$ in second-order Taylor remainder (`main.tex`, Section 7, eq. (26))**:
   - **Printed statement**: $q(x) = q''(\xi) \cdot x^2$ for some $\xi \in [0, x]$.
   - **Mathematical correction**: Since $q(0) = q'(0) = 0$, Lagrange's Taylor formula gives
     $$q(x) = \frac{1}{2} q''(\xi) x^2 \quad \text{for some } \xi \in (0, x).$$
   - **Formalization**: Proved in `tangencyAuxQ_eq_half_deriv2_mul_sq`, with a counterexample showing $q(x) \neq q''(\xi) x^2$ for all $\xi \in [0, x]$ at $(k_1, k_{-1}, k_2, x) = (1, 1, 1, 1/10)$ in `erratum_taylor_half_factor_counterexample` (`AppendixSharpEstimates.lean`).

3. **Domain condition for the interior minimum of $\eta(\xi)$ (`main.tex`, Section 7, second bullet)**:
   - **Printed statement**: For $k_{-1} < k_2$ and $x \le 2(k_2 - k_{-1})$, the minimum of $\eta(\xi) = (\xi + k_{-1} - k_2)^2 + 4 k_{-1} k_2$ on $[0, x]$ is stated to appear at $\xi = k_2 - k_{-1}$ with value $4 k_{-1} k_2$.
   - **Mathematical correction**: The point $\xi = k_2 - k_{-1}$ lies in $[0, x]$ only when $k_2 - k_{-1} \le x \le 2(k_2 - k_{-1})$; when $0 < x < k_2 - k_{-1}$, $\eta$ is strictly decreasing on $[0, x]$ and attains its minimum on $[0, x]$ at $\xi = x$, though $4 k_{-1} k_2 \le \eta(\xi)$ remains a valid global lower bound.
   - **Formalization**: Proved in `tangencyAuxEta_bounds_of_lt_le` and witnessed at $(k_{-1}, k_2, x) = (1, 3, 1)$ in `erratum_eta_minimum_domain_counterexample` (`AppendixSharpEstimates.lean`).

4. **Reversed intermediate upper inequality (`main.tex`, Section 7, eq. (28))**:
   - **Printed statement**: $\mu \le \frac{2 k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{(k_{-1} + k_2)^3} \le \frac{2 k_{-1} k_1 e_0}{(k_{-1} + k_2)^2}$ for $k_{-1} \ge k_2$.
   - **Mathematical correction**: Both upper bounds on $\mu$ hold individually (in fact $\mu \le \frac{k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{(k_{-1} + k_2)^3}$ and $\mu \le \varepsilon_{RS} \le \frac{2 k_{-1} k_1 e_0}{(k_{-1} + k_2)^2}$), but the intermediate inequality between the two right-hand sides reverses direction because $k_{-1} + k_2 + k_1 e_0 > k_{-1} + k_2$ for $k_1 e_0 > 0$.
   - **Formalization**: Sharp upper bounds proved in `sqssTangencyViolation_upper_of_ge`, and the reversed intermediate step disproved for all $k_1, k_{-1}, k_2, e_0 > 0$ in `erratum_upper_step_eq34_counterexample` (`AppendixSharpEstimates.lean`).

5. **Omitted factor $1/2$ in the lower bounds for $\mu$ (`main.tex`, Section 7, eqs. (29), (31), (32))**:
   - **Printed statement**:
     - Eq. (29) ($k_{-1} \ge k_2$) and eq. (32) ($k_{-1} < k_2$, $k_1 e_0 > 2(k_2 - k_{-1})$): $\mu \ge \frac{k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{((k_{-1} + k_2 + k_1 e_0)^2 - 4 k_2 k_1 e_0)^{3/2}}$.
     - Eq. (31) ($k_{-1} < k_2$, $k_1 e_0 \le 2(k_2 - k_{-1})$): $\mu \ge \frac{k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{(k_{-1} + k_2)^3}$.
   - **Mathematical correction**: Propagating the factor $1/2$ from $q(x) = \frac{1}{2} q''(\xi) x^2$ into the lower estimates yields the sharp lower bounds
     $$\mu \ge \frac{k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{2 ((k_{-1} + k_2 + k_1 e_0)^2 - 4 k_2 k_1 e_0)^{3/2}} \quad \text{and} \quad \mu \ge \frac{k_{-1}(k_{-1} + k_2 + k_1 e_0) k_1 e_0}{2 (k_{-1} + k_2)^3},$$
     respectively (while the secondary lower bounds $\mu \ge \frac{k_{-1} k_1 e_0}{(k_{-1} + k_2 + k_1 e_0)^2}$ and $\mu \ge \frac{k_{-1} k_1 e_0}{(k_{-1} + k_2)^2}$ hold unconditionally).
   - **Formalization**: Sharp lower bounds proved in `sqssTangencyViolation_lower_of_ge`, `sqssTangencyViolation_lower_of_lt_le`, and `sqssTangencyViolation_lower_of_lt_gt`, with counterexamples to the unhalved lower bounds at $(k_1, k_{-1}, k_2, e_0) = (1, 1, 1, 1/10)$ (`erratum_lower_bound_eq35_counterexample`), $(1, 1, 2, 1)$ (`erratum_lower_bound_eq37_counterexample`), and $(1, 99/100, 1, 1/10)$ (`erratum_lower_bound_eq38_counterexample`) in `AppendixSharpEstimates.lean`.

## Source & Attribution

- **Title**: *On the anti-quasi-steady-state conditions of enzyme kinetics*
- **Author(s)**: Justin Eilertsen, Santiago Schnell, Sebastian Walcher
- **Copyright**: Copyright © 2021 Justin Eilertsen, Santiago Schnell, Sebastian Walcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04098 (`arXiv:2112.04098v3`); DOI: https://doi.org/10.1016/j.mbs.2022.108870; Mathematical Biosciences, Volume 350, August 2022, 108870
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, algebraic identities, differential-inequality envelopes, sharp appendix estimates, and parameter counterexamples in `main.tex` (`arXiv:2112.04098v3`) are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2112_04098`. Illustrative numerical trajectory plots (Figures 1–7) are represented by the exact analytical parameter inequalities and sample parameter points proved in the modules. Source statement discrepancies in `arXiv:2112.04098v3` are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2112_04098.MichaelisMentenModel`](Papers/arxiv_2112_04098/MichaelisMentenModel.lean) | Reduction of `ODE.michaelisMentenNetwork` to the planar irreversible Michaelis--Menten ODE (`mmDrift`), total enzyme conservation `e + c = e₀`, Jacobian at `(0, 0)`, sQSSA manifold and reduced drift, dimensionless qualifiers (`ε_HTA`, `ε_SSl`, `ε_BdBS`, `ε_T`, `ε_RS`), and Tzafriri's bound `ε_T ≤ K / (4 K_M) ≤ 1 / 4`. |
| [`Papers.arxiv_2112_04098.LocalAttractivity`](Papers/arxiv_2112_04098/LocalAttractivity.lean) | Linear planar node contraction ratio `exp(1 - λ₂ / λ₁)`, characteristic-polynomial characterization of `λ₁ / λ₂` (`lemma_elemlem_ge`, `lemma_elemlem_le`, `lemma_elemlem_eq`), ordered eigenvalues `λ₂ ≤ λ₁ < 0` and local asymptotic stability of `(0, 0)`, parameter-space characterization of `λ₁ / λ₂` (`proposition_one_ge`, `proposition_one_le`, `proposition_one_eq`), Reich--Selkov comparison (`remark_two_le_epsRS`), simplex normalization `ψ(â, ĉ)`, and persistence of `λ₁ / λ₂ = 1` despite `ε_T ≤ 1 / 4`. |
| [`Papers.arxiv_2112_04098.LocalTangency`](Papers/arxiv_2112_04098/LocalTangency.lean) | Slow eigenvector slope `α > 0`, tangency violation `μ = |k_{-1}(g'(0) - α) / λ₁|`, timescale distortion factor `exp(μ)`, strict convexity of `q(x)`, strict timescale underestimation `|h'(0)| > |λ₁|` (`μ > 0`), bounds `max((e₀ - K_M) / (2 K_M), 0) ≤ μ ≤ ε_RS`, amplification example, and Calder--Siegel `σ`-isocline (`μ = 0`). |
| [`Papers.arxiv_2112_04098.ShortTermValidity`](Papers/arxiv_2112_04098/ShortTermValidity.lean) | Positive invariance of `[0, s₀] × [0, e₀]`, differential inequalities on `Λ = {(s, c) : 0 ≤ c ≤ e₀ ∧ ŝ ≤ s ≤ s₀}`, exponential envelopes `L₀(1 - exp(-λ₀ t))` and `L̂(1 - exp(-λ̂ t))`, and sQSS corridor width bounds. |
| [`Papers.arxiv_2112_04098.AppendixSharpEstimates`](Papers/arxiv_2112_04098/AppendixSharpEstimates.lean) | Exact rational-radical formula for `μ`, second-order Lagrange Taylor identity `q(x) = (1 / 2) q''(ξ) x²`, case analysis of `η(ξ)` and `q''(ξ)` on `[0, x]`, sharp upper and lower bounds on `μ` across all parameter regimes, and counterexamples for source statement discrepancies. |
