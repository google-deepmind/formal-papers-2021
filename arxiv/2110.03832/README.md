# Budget-Constrained Rail Electrification Modeling Using Symmetric Traffic Assignment

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, cost formulations, Jacobian symmetry and positive-semidefiniteness analysis, static traffic assignment uniqueness, Algorithm B flow-shift optimality derivation, and corridor pruning characterization in Priyadarshan N. Patil, Rydell Walthall, and Stephen D. Boyles, *Budget-constrained rail electrification modeling using symmetric traffic assignment -- a North American case study* (`arXiv:2110.03832v2`, `Revised_manuscript_v1.tex`).

## Formalization Notes

Recorded for `Revised_manuscript_v1.tex` (`arXiv:2110.03832v2`).

1. **Omitted shift increment in the separable link integral (`Revised_manuscript_v1.tex`, Section 5, unnumbered display for $F(\Delta x)$, line 372)**:
   - **Compiled statement**: In the expression for the Beckmann potential after a flow shift $\Delta x$, the third summation over separable links $k \in A_3$ is written as
     $$\sum_{k=2p+1}^m \int_0^{x_k} c_k(s)\,ds$$
     without the flow shift increment $+\Delta x_k$ in the upper integration limit, even though differentiating $F(\Delta x)$ on line 386 yields $\sum_{k=2p+1}^m c_k(x_k + \Delta x_k) I_k$.
   - **Note**: Without $+\Delta x_k$ in the upper limit, the third summation is constant with respect to $\Delta x$ and has derivative $0$, which disagrees with $c_k(x_k + \Delta x_k) I_k$ whenever $c_k(x_k + \Delta x_k) I_k \neq 0$.
   - **Counterexample and formalization**: Formalized in `Papers/arxiv_2110_03832/AlgorithmBFlowShift.lean` as `errata_unshifted_third_sum_deriv_ne` (taking $c_k(s) = 1$, $x_k = 0$, $I_k = 1$, where the derivative of the unshifted integral is $0 \neq 1$). The corrected potential with upper limit $x_k + \Delta x_k$ is formalized in `beckmannPotential` and differentiated in `hasDerivAt_beckmannPotential_shift`.

2. **Swapped partial-derivative evaluation arguments in the cross-term integral (`Revised_manuscript_v1.tex`, Section 5, unnumbered display after line 399, line 404)**:
   - **Compiled statement**: After applying the Jacobian symmetry condition $\frac{\partial c_j}{\partial x_{i(j)}} = \frac{\partial c_i}{\partial x_{j(i)}}$, the cross-derivative integral is written as
     $$\sum_{j=p+1}^{2p} \int_0^{x_j + \Delta x_j} \frac{\partial c_i}{\partial x_{j(i)}}(s, x_{i(j)} + \Delta x_{i(j)}) I_{i(j)}\,ds$$
     and evaluated via the Fundamental Theorem of Calculus to $c_i(x_i + \Delta x_i, x_{j(i)} + \Delta x_{j(i)}) - c_i(x_i + \Delta x_i, 0)$.
   - **Note**: Because $c_i(u, v)$ takes link $i$'s own flow in its first slot and counterpart link $j(i)$'s flow in its second slot (line 329), $\frac{\partial c_i}{\partial x_{j(i)}}$ is the partial derivative with respect to the *second* argument. Integrating over $s \in [0, x_{j(i)} + \Delta x_{j(i)}]$ with $s$ placed in the *first* slot does not equal $c_i(x_i + \Delta x_i, x_{j(i)} + \Delta x_{j(i)}) - c_i(x_i + \Delta x_i, 0)$.
   - **Counterexample and formalization**: Formalized in `Papers/arxiv_2110_03832/AlgorithmBFlowShift.lean` as `errata_swapped_partial_slot_counterexample` using $c_1(u, v) = u^2 v$ and $c_2(v, u) = \frac{1}{3} u^3$, which satisfy the symmetry condition $\partial_2 c_2(v, u) = u^2 = \partial_2 c_1(u, v)$, while $\int_0^2 \partial_2 c_1(s, 1)\,ds = \frac{8}{3} \neq 2 = c_1(1, 2) - c_1(1, 0)$. Evaluating $\int_0^{x_{j(i)} + \Delta x_{j(i)}} \partial_2 c_i(x_i + \Delta x_i, s)\,ds$ yields the intended telescoping difference in `hasDerivAt_beckmannPotential_shift`.

3. **Strict monotonicity hypotheses on separable sub-link costs (`Revised_manuscript_v1.tex`, Section 3 vs. Section 4 Eq. (13))**:
   - **Formalization detail**: In `Papers/arxiv_2110_03832/JacobianMonotonicity.lean`, `dieselElectric_operator_strictMono` (and `dieselElectric_pair_strictMono`) assumes `StrictMonoOn` on $[0, \infty)$ for the separable sub-link cost functions `cDiesel` and `cElec`. This matches Section 3's general functional description, where the separable fuel/resistance costs $c''_D(x_D)$ and $c''_E(x_E)$ are flow-dependent. By contrast, Section 4 Eq. (13) fixes the fuel cost term as a constant independent of link flow; under that constant-fuel instantiation, only operator monotonicity (`dieselElectric_operator_monotone`) and Jacobian positive semidefiniteness (`dieselElectricJacobian_posSemidef`) hold on split-link flows, whereas strict monotonicity on individual sub-link flows fails whenever $x_D + x_E = y_D + y_E$ with $(x_D, x_E) \neq (y_D, y_E)$.

4. **Curve resistance coefficient (`Revised_manuscript_v1.tex`, Section 4.3, line 252 vs. Eq. (14) line 269)**:
   - **Compiled statement**: In Section 4.3, the curve resistance prose (line 252) specifies $0.45836\,m_T g \arcsin\!\left(\frac{30.48}{2r}\right)$, whereas Eq. (14) (line 269) prints $0.4536\,m_T g \arcsin\!\left(\frac{15.24}{r_i}\right)$.
   - **Formalization detail**: `NetworkModel.totalResistance` in `Papers/arxiv_2110_03832/NetworkModel.lean` uses the curve resistance coefficient `0.45836` from line 252 rather than Eq. (14)'s printed `0.4536`.

5. **Separable link partition and global $\mathbb{R}$ regularity in Section 5 (`JacobianMonotonicity.lean` and `AlgorithmBFlowShift.lean`)**:
   - **Separable link set $A_3$**: In `Papers/arxiv_2110_03832/JacobianMonotonicity.lean`, `dieselElectricSystem` specializes `PairwiseLinkSystem` to parallel diesel-electric link pairs `SplitLink A` with `A_3 = Empty`, while `dieselElectricWithSeparableSystem` (and `dieselElectricWithSeparable_hasDerivAt_beckmannPotential_shift` in `Papers/arxiv_2110_03832/AlgorithmBFlowShift.lean`) extends the specialization to `SplitLink A ⊕ S` with arbitrary separable links `A_3 = S` (modeling yard mode-switching links).
   - **Regularity domain**: `IsSymmetricPairwiseCost` and `hasDerivAt_beckmannPotential_shift` (and its corollaries) in `Papers/arxiv_2110_03832/AlgorithmBFlowShift.lean` assume global `HasDerivAt`, `ContDiff ℝ 1`, and `Continuous` hypotheses on $\mathbb{R}$ rather than restricting to $[0, \infty)$; this holds for the paper's polynomial BPR link cost functions ($\beta = 4$).

## Source & Attribution

- **Title**: *Budget-constrained rail electrification modeling using symmetric traffic assignment -- a North American case study*
- **Author(s)**: Priyadarshan N. Patil, Rydell Walthall, Stephen D. Boyles
- **Copyright**: Copyright © 2021 Priyadarshan N. Patil, Rydell Walthall, Stephen D. Boyles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03832 (`arXiv:2110.03832v2`, `Revised_manuscript_v1.tex`); DOI: https://doi.org/10.1061/(ASCE)IS.1943-555X.0000682; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formal results are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes all analytical definitions, cost formulae, bilevel network design constraints, Jacobian symmetry and positive semidefiniteness, link performance monotonicity and traffic assignment uniqueness, Algorithm B flow-shift optimality, budget-cost scaling equivalence, and yard-to-yard candidate corridor pruning in Sections 2.3, 3, 4, 5, and 6 of `Revised_manuscript_v1.tex`.
- Sections 6–7 empirical GIS/FAF4 dataset inputs and genetic algorithm numerical experiments on the North American rail network are computational case studies rather than mathematical theorems and lie outside the formal theorem scope.
- Display typos and modeling clarifications in Sections 3–5 (`Revised_manuscript_v1.tex`) are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2110_03832/NetworkModel.lean` — parallel diesel-electric sub-link expansion (`SublinkMode`, `SplitLink`, `totalSplitLinkCost_eq`), terrain-interpolated link electrification cost (`linkElectrificationCost`), BPR rail link delay (`bprDelay`, `bprDelayNat`), generalized per-ton cost (`generalizedLinkCost`, `generalizedLinkCost_decomp`), train resistance (`totalResistance`), mechanical power (`requiredPower`), bilevel RNDP constraints (`IsBudgetFeasible`, `IsLowerLevelFlowFeasible`, `upperLevelUsageCost`), budget-cost scaling equivalence (`isBudgetFeasible_scale_iff`), and yard-to-yard candidate corridor characterization (`HasNoIntermediateYard`, `candidateCorridor_iff`).
- `Papers/arxiv_2110_03832/JacobianMonotonicity.lean` — partitioned pairwise-interacting link cost system (`PairwiseLinkSystem`, `dieselElectricSystem`, `dieselElectricWithSeparableSystem`), chain-rule cross-partial derivatives (`hasDerivAt_dieselCost_electric`, `hasDerivAt_electricCost_diesel`), symmetry and positive semidefiniteness of the cost Jacobian (`dieselElectricJacobian_isSymm`, `twoByTwoSymmetricBlock_posSemidef`, `dieselElectricJacobian_posSemidef`), monotonicity and strict monotonicity of link performance functions (`bprDelayNat_monotoneOn`, `bprDelayNat_strictMonoOn`, `dieselElectric_operator_monotone`, `dieselElectric_operator_strictMono`), and static traffic assignment variational inequality uniqueness (`tap_vi_solution_unique`).
- `Papers/arxiv_2110_03832/AlgorithmBFlowShift.lean` — coordinate-path Beckmann potential (`beckmannPotential`), symmetry predicate (`IsSymmetricPairwiseCost`), Leibniz-rule and Fundamental Theorem of Calculus directional derivative of flow shifts (`hasDerivAt_beckmannPotential_shift`, `hasDerivAt_beckmannPotential_coord`), Algorithm B route-cost equalization optimality condition (`beckmannPotential_routeShift_deriv_eq_zero_iff`), convex shift minimization (`beckmannPotential_shift_isMinOn_of_monotone`), diesel-electric specializations (`dieselElectric_hasDerivAt_beckmannPotential_shift`, `dieselElectricWithSeparable_hasDerivAt_beckmannPotential_shift`), and Section 5 display counterexamples (`errata_unshifted_third_sum_deriv_ne`, `errata_swapped_partial_slot_counterexample`).
- `## Formalization Notes` — documented statement discrepancies and formalization notes for Sections 3–5 of `Revised_manuscript_v1.tex`.
