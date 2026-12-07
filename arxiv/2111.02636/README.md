# Formalization of `arXiv:2111.02636v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section documents a repairable statement discrepancy identified while formalizing
Shaolin Ji, Shige Peng, Ying Peng, and Xichuan Zhang, *A Novel Control Method for Solving
High-Dimensional Hamiltonian Systems Through Deep Neural Networks* (`arXiv:2111.02636v2`,
DOI `10.1137/24m1647084`, *SIAM Journal on Scientific Computing*, 2025).

### 1. Assumption 1(ii) Monotonicity Sign vs. Convexity of the Hamiltonian

- **Source location**: `2021-1120-Hsys.tex`, Section 2.1,
  `Assumption 1(ii)` (lines `254–260`), standing strict-convexity hypothesis on
  $H$ (`line 205`), `Theorem 2` (lines `332–358`), and `Proposition 3`
  (lines `447–477`).
- **Note**: On line `205`, the paper assumes throughout that $H(t, x, y, z)$ is strictly
  convex with respect to $(y, z)$. On lines `224–229`, the Hamiltonian FBSDE operator is defined as
  $$A(t, w) = \bigl(-H_x(t, w),\; H_y(t, w),\; H_z(t, w)\bigr), \qquad w = (x, y, z).$$
  Lines `254–260` state `Assumption 1(ii)` with constant $\beta_2 > 0$ as:
  $$\langle A(t, w) - A(t, w'),\; w - w' \rangle \le -\beta_2 |w - w'|^2, \qquad
    \langle -\Phi_x(x) + \Phi_x(x'),\; x - x' \rangle \ge \beta_2 |x - x'|^2.$$
  However, for any $n \ge 1$ and $d \ge 1$, convexity of $(y, z) \mapsto H(t, x, y, z)$ implies
  monotonicity of $(H_y, H_z)$ in $(y, z)$: setting $w = (x, y, z)$ and $w' = (x, y', z')$ with
  $(y, z) \ne (y', z')$ gives
  $$\langle A(t, w) - A(t, w'),\; w - w' \rangle =
    \langle H_y(t, x, y, z) - H_y(t, x, y', z'),\; y - y' \rangle +
    \langle H_z(t, x, y, z) - H_z(t, x, y', z'),\; z - z' \rangle \ge 0 > -\beta_2 |w - w'|^2,$$
  contradicting the first inequality of `Assumption 1(ii)` as written. Consequently, no $C^1$
  function $H$ convex (or strictly convex) in $(y, z)$ can satisfy the negative-monotonicity form
  of `Assumption 1(ii)` for any $n \ge 1$, $d \ge 1$, making the joint hypotheses of Theorem 2 and
  Proposition 3 uninhabited under the literal sign.
- **Disproofs (proved under standard Lean axioms in `Papers/arxiv_2111_02636/HamiltonianWellPosedness.lean`)**:
  - `Papers.arxiv_2111_02636.not_convexOn_and_negMonotone`: no function $H$ whose $(y, z)$-fibers
    are `ConvexOn ℝ Set.univ` satisfies `SatisfiesAssu1NegMonotone` for any $n \ge 1$ (any $d \ge 0$).
  - `Papers.arxiv_2111_02636.not_strictConvexOn_and_negMonotone`: the same impossibility under
    `StrictConvexOn ℝ Set.univ`.
  - `Papers.arxiv_2111_02636.not_satisfiesAssu1PosMonotone_and_negMonotone`: positive and negative
    monotonicity (`SatisfiesAssu1PosMonotone` and `SatisfiesAssu1NegMonotone`) are mutually
    inconsistent for every $n \ge 1$.
- **Repair & Formalization**:
  In the underlying Peng–Wu (1999) monotonicity convention for $G = -I_n$ (matching
  `Theorem 2.6` of Wu 1999 / Hu–Peng 1995), the inner-product signs in `Assumption 1(ii)` are
  reversed to positive monotonicity:
  $$\langle A(t, w) - A(t, w'),\; w - w' \rangle \ge \beta_2 |w - w'|^2, \qquad
    \langle -\Phi_x(x) + \Phi_x(x'),\; x - x' \rangle \le -\beta_2 |x - x'|^2,$$
  formalized as `Papers.arxiv_2111_02636.SatisfiesAssu1PosMonotone`.
  - **Theorem 1** holds under **both** sign conventions
    (`thm1_ham_sys_exists_posMonotone`, `thm1_ham_sys_exists_negMonotone`, `thm1_ham_sys_unique`,
    `thm1_ham_sys_exists_unique`), with explicit non-vacuity witnesses for both
    (`exists_nontrivial_ham_sys_posMonotone_witness`, `exists_nontrivial_ham_sys_negMonotone_witness`).
  - **Theorem 2** (`thm2_optimalControl_solves_hamiltonianSystem`), **Proposition 3**
    (`prop3_dualPreFunc_reformulation`), and the **Equivalence Theorem**
    (`isOptimalControl_iff_hamiltonianSystem`) are formalized and proved under the repaired
    `SatisfiesAssu1PosMonotone` hypothesis (and `thm2_without_monotonicity` additionally covers the
    monotonicity-free case discussed in Section 2.2), where joint satisfiability holds
    non-vacuously.

## Source & Attribution

- **Title**: *A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep Neural Networks*
- **Author(s)**: Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang
- **Copyright**: Copyright © 2025 Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02636 (`arXiv:2111.02636v2`); DOI: https://doi.org/10.1137/24m1647084; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This Lean 4 formalization (`namespace Papers.arxiv_2111_02636`) covers all mathematical
definitions, assumptions, lemmas, propositions, theorems, algorithms, and analytical example
derivations in `2021-1120-Hsys.tex` (`arXiv:2111.02636v2`), proved
completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms:

1. **Hamiltonian FBSDE well-posedness (Section 2.1)**: adapted solutions (`IsHamiltonianSolution`),
   Lipschitz/monotonicity conditions (`SatisfiesAssu1Lipschitz`, `SatisfiesAssu1NegMonotone`,
   `SatisfiesAssu1PosMonotone`), existence and uniqueness (`thm1_ham_sys_unique`,
   `thm1_ham_sys_exists_posMonotone`, `thm1_ham_sys_exists_negMonotone`, `thm1_ham_sys_exists_unique`),
   the sign discrepancy in `Assumption 1(ii)` (see [Formalization Notes](#formalization-notes)), and joint
   non-vacuity witnesses on `piGluedWienerProcess (Fin 1)`.
2. **Stochastic maximum principle & control-Hamiltonian equivalence (Section 2.2)**:
   Legendre-Fenchel cost functional `legendreCost`, `SatisfiesAssu2`, a standalone proof of
   Bensoussan's linear-state stochastic maximum principle (`stochasticMaximumPrinciple_linear`,
   `stochasticMaximumPrinciple_legendreCost`), `thm2_optimalControl_solves_hamiltonianSystem`
   (`Theorem 2`), `prop3_dualPreFunc_reformulation` (`Proposition 3`), and the full bidirectional
   equivalence `isOptimalControl_iff_hamiltonianSystem`
   together with `optimalControl_of_isHamiltonianSolution` and `strictConvexOn_dual_legendreCost`.
3. **Section 2.2 generalizations & Section 3 deep neural network algorithms**:
   - Affine drift/diffusion extension `b(u) = α₁ + α₂ u`, `σ(v) = β₁ + β₂ v`
     (`affineControl_legendre_biconjugacy`).
   - Monotonicity-free optimal-control-to-Hamiltonian theorem (`thm2_without_monotonicity`) and an
     explicit non-uniqueness example (`exists_nonunique_hamiltonianSolution_without_monotonicity`).
   - Euler-Maruyama discretization (`eulerMaruyamaNode`, `discreteCost`), shared-parameter feedforward
     architecture (`IsPaperArchNet`, matching Figure `Network_Algo1`), Algorithm 1 (`alg1Loop`) and
     Algorithm 2 (`alg2Loop`, `case2Loss1`, `case2Loss2`, `case2MaxObjective`), discrete stationarity
     equivalences (`case2Loss2_eq_zero_iff`, `case2Loss1_le_discreteCost_and_eq_iff`), continuous-time
     Case-2 dual equivalence (`dualPreCostFunctional_le_costFunctional_and_eq_iff`,
     `constrainedDualOpt_iff_isOptimalControl`), and non-vacuity (`exists_nontrivial_algorithm_witness`).
4. **Section 4 analytical examples & benchmark systems**:
   - **Example 1** (Eqs. (4.1)–(4.3)): linear-quadratic Hamiltonian, closed-form
     Legendre transform `|u - x|² + (1/4)|v|²`, Riccati connection (`isHamiltonianSolution_ex1_of_riccati`,
     exact spectral solution `ex1RiccatiK` for `ex1BenchmarkMatrix`), uniqueness (`isHamiltonianSolution_ex1_indist`,
     `exists_unique_ex1_benchmark`), optimal feedback control (`ex1_optimalControl_of_isHamiltonianSolution`,
     `ex1_isOptimalControl_iff_hamiltonianSystem`, `ex1_benchmark_optimalControl`), and non-monotonicity
     checks (`not_satisfiesAssu1PosMonotone_ex1H`, `not_satisfiesAssu1NegMonotone_ex1H`).
   - **Example 2** (Eqs. (4.4)–(4.7)): trigonometric nonlinear Hamiltonian with
     affine-controlled state, exact Legendre cost `(1/2)(|x|² + |u|² + |v|²)`, biconjugacy
     (`ex2_extendedHamiltonian_biconjugacy`), controlled-to-Hamiltonian mapping
     (`ex2_controlled_of_isHamiltonianSolution`), expectation formula for `y₀`
     (`ex2_y0_expectation_of_controlledBSDE`), failure of global local uniform convexity at `0`
     (`not_isLocallyUniformlyConvex_ex2H_zero`), and a non-vacuous witness (`exists_nontrivial_ex2_control_witness`).
   - **Example 3** (Eqs. (4.8)–(4.10)): log-sum-exp Hamiltonian, softmax gradient
     Lipschitz bound (`norm_ex3Softmax_sub_le`), `SatisfiesAssu1Lipschitz` (`satisfiesAssu1Lipschitz_ex3H`),
     `SatisfiesAssu2` (`satisfiesAssu2_legendreCost_ex3H`), non-monotonicity in both signs
     (`not_satisfiesAssu1PosMonotone_ex3H`, `not_satisfiesAssu1NegMonotone_ex3H`), and Algorithm 2
     stationarity (`ex3_optimalControl_solves_hamiltonianSystem`, `ex3_dualPreFunc_stationarity_iff`,
     `ex3_case2Loss_stationarity`).
   - Empirical neural-network training plots and tables comparing Adam runs of Algorithms 1–2 against
     Deep FBSDE and MATLAB `ODE45` in Section 4 (`Table 1`, `Figures 2–5`) are experimental benchmark
     measurements rather than deductive theorems.
   - Minor typographic slips in the source LaTeX (such as "minimum" for maximum at line `498`,
     `h(t,x,y,v,y,z)` for `h(t,x,u,v,y,z)` at line `1059`, and omitted `\mathrm{d}t` inside integrals
     at lines `452`, `875`, and `1069`) are read in accordance with the surrounding equations.

## Module Map

- `Papers/arxiv_2111_02636/Defs.lean`: Euclidean/Frobenius carriers (`State`, `MatrixSpace`,
  `DualSpace`, `PhaseSpace`), Hamiltonian gradients and operator `A`, adapted solutions, Assumptions 1–2,
  Legendre cost, and controlled SDE state.
- `Papers/arxiv_2111_02636/HamiltonianWellPosedness.lean`: Section 2.1 Theorem 1 (both monotonicity
  signs), Assumption 1(ii) disproofs, and non-vacuity witnesses.
- `Papers/arxiv_2111_02636/StochasticMaximumPrinciple.lean`: standalone proof of the linear-state
  stochastic maximum principle (`stochasticMaximumPrinciple_linear`,
  `stochasticMaximumPrinciple_legendreCost`).
- `Papers/arxiv_2111_02636/MainTheorems.lean`: Section 2.2 Theorem 2,
  Proposition 3, biconjugacy, and supporting convexity/growth bounds.
- `Papers/arxiv_2111_02636/Equivalence.lean`: strict convexity of `legendreCost`, converse from
  Hamiltonian solutions to optimal controls, and bidirectional equivalence.
- `Papers/arxiv_2111_02636/NumericalMethod.lean`: Section 3 time partitions, Euler-Maruyama rollout,
  neural architecture `IsPaperArchNet`, Algorithms 1–2, and discrete stationarity theorems.
- `Papers/arxiv_2111_02636/RemarksAndDualCase.lean`: Section 2.2 affine-control and non-monotone
  extensions, plus Section 3.2 continuous-time Case-2 dual reformulation.
- `Papers/arxiv_2111_02636/Examples.lean`: Section 4 Example 1–3 definitions, gradients, Riccati
  bridge, closed-form Legendre computations, Example 2 degeneracy at `0`
  (`not_isLocallyUniformlyConvex_ex2H_zero`), and Example 3 non-monotonicity checks
  (`not_satisfiesAssu1PosMonotone_ex3H`, `not_satisfiesAssu1NegMonotone_ex3H`).
- `Papers/arxiv_2111_02636/ExamplesUniqueness.lean`: Example 1 spectral Riccati uniqueness,
  benchmark matrix solution, and non-monotonicity checks.
- `Papers/arxiv_2111_02636/ExampleControls.lean`: Example 1 Lipschitz proof, optimal feedback control,
  control uniqueness, and benchmark optimality.
- `Papers/arxiv_2111_02636/Example2Controls.lean`: Example 2 affine-control biconjugacy, optimal
  control mapping, `y₀` expectation formula, and non-vacuity witness.
- `Papers/arxiv_2111_02636/Example3Controls.lean`: Example 3 softmax Lipschitz estimate,
  Assumptions 1(i) and 2, non-monotone optimality, and Algorithm 2 stationarity.
- `## Formalization Notes`: statement discrepancy and sign repair for Assumption 1(ii).

### Supporting Reusable Libraries (`PaperLib/`)

- `PaperLib.Analysis.Convex.ParametricLegendre`: parametric Legendre-Fenchel duality and envelope
  differentiability.
- `PaperLib.Probability.StochasticCalculus.MultiMartingaleRepresentationExt`: multidimensional
  Brownian martingale representation theorem.
- `PaperLib.Probability.StochasticCalculus.MultiGridExponential`: multidimensional exponential
  martingale estimates on time grids.
- `PaperLib.Probability.StochasticCalculus.VectorItoCalculus`: vector-valued multidimensional Itô
  calculus and integration by parts.
- `PaperLib.Probability.StochasticCalculus.LinearBSDEExt`: linear BSDE well-posedness and comparison.
- `PaperLib.Probability.StochasticCalculus.{MonotoneFBSDE,MonotoneFBSDEIteration,MonotoneFBSDEContraction,MonotoneFBSDEContinuation,MonotoneFBSDEExistence}`:
  coupled monotone FBSDE energy estimates, Picard contraction, and method-of-continuity existence
  and uniqueness.
