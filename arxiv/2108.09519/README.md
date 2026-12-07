# Formalization of `arXiv:2108.09519v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Qing Xia, Jeffrey W. Banks, William D. Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, and Donald W. Schwendeman, *"High-order accurate schemes for Maxwell's equations with nonlinear active media and material interfaces"*, `arXiv:2108.09519v1` (Journal of Computational Physics, DOI: `10.1016/j.jcp.2022.111051`).

## Formalization Notes

The notes below record statements in the compiled LaTeX source of `arXiv:2108.09519v1` (*High-order accurate schemes for Maxwell's equations with nonlinear active media and material interfaces*, Qing Xia, Jeffrey W. Banks, William D. Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman; DOI: `10.1016/j.jcp.2022.111051`) that require minor algebraic repairs relative to the literal displayed formulas under the paper's standing assumptions, together with their verified formal repairs.

### 1. Polarization-Rate Energy Estimate in Appendix B (`tex/stability.tex`, lines 295–296)

- **Compiled statement**: In Appendix B (`tex/stability.tex`, lines 295–296), the intermediate polarization-rate estimate leading to Theorem 1 writes:
  $$\|\partial_t \mathbf{P}\|^2 = \sum_{(j,i)\in \mathcal{T}} \|\partial_t \mathbf{P}_{ji}\|^2 \le \left(\min_{(j,i)\in\mathcal{T}} \delta_{ji}^{-1}\right) \mathcal{E}_{PN},$$
  where $\mathbf{P} = \sum_{(j,i)\in\mathcal{T}} \mathbf{P}_{ji}$ and
  $$\mathcal{E}_{PN}(t) = \sum_{(j,i)\in\mathcal{T}} \delta_{ji}\left\{\frac{1}{2}\|\partial_t \mathbf{P}_{ji}\|_{L^2}^2 + \frac{\omega_{ji}^2}{2}\|\mathbf{P}_{ji}\|_{L^2}^2\right\} + \frac{\mathcal{K}}{2}\|\mathbf{N}\|_{L^2}^2.$$
- **Note**: Two factors are omitted in the compiled display:
  1. Each term in $\mathcal{E}_{PN}$ carries the kinetic-energy prefactor $\frac{1}{2}\delta_{ji}$, so $\|\partial_t \mathbf{P}_{ji}\|_{L^2}^2 \le 2\delta_{ji}^{-1}\mathcal{E}_{PN}$ (with a factor of $2$, not $1$).
  2. Since $\partial_t\mathbf{P} = \sum_{(j,i)\in\mathcal{T}} \partial_t\mathbf{P}_{ji}$, Cauchy–Schwarz gives $\|\partial_t\mathbf{P}\|_{L^2}^2 \le |\mathcal{T}|\sum_{(j,i)\in\mathcal{T}}\|\partial_t\mathbf{P}_{ji}\|_{L^2}^2$ rather than equality when $|\mathcal{T}| \ge 2$ and the polarizations are non-orthogonal, and summing over $(j,i)\in\mathcal{T}$ introduces a factor of $\sum_{(j,i)\in\mathcal{T}}\delta_{ji}^{-1}$ (or $|\mathcal{T}|\max_{(j,i)}\delta_{ji}^{-1}$) rather than $\min_{(j,i)}\delta_{ji}^{-1}$.
- **Formal counterexample and repair**:
  - **Counterexample**: `Papers.arxiv_2108_09519.paper_eq_PtvBound_false` (`Papers/arxiv_2108_09519/ExamplesAndCounterexamples.lean`) instantiates a counter-phased two-transition solution (`exampleWave_isPairedSolution`) on $\Omega = B_1(0) \subset \mathbb{R}^3$ for the four-level medium with $\delta_{30} = \delta_{21} = 2$. At $t = \pi/2$, $\sum_{(j,i)\in\mathcal{T}}\|\partial_t\mathbf{P}_{ji}(\pi/2)\|_{L^2(\Omega)}^2 = 2\,\mathrm{vol}(B_1(0))$, whereas $(\min_{(j,i)}\delta_{ji}^{-1})\,\mathcal{E}_{PN}(\pi/2) = \frac{1}{2}\cdot 2\,\mathrm{vol}(B_1(0)) = \mathrm{vol}(B_1(0))$.
  - **Amended bound**: `Papers.arxiv_2108_09519.totalPolarization_deriv_normSq_le` (`Papers/arxiv_2108_09519/EnergyStability.lean`) proves the valid sharp inequality
    $$\|\partial_t\mathbf{P}(t)\|_{L^2(\Omega)}^2 \le K_p\,\mathcal{E}_{PN}(t), \qquad K_p = 2|\mathcal{T}|\sum_{(j,i)\in\mathcal{T}}\delta_{ji}^{-1} > 0,$$
    which preserves the main long-time exponential growth result (Appendix B, Theorem 1; `maxwellMLA_longTime_energy_stability`, `tex/stability.tex`, lines 348–362) verbatim.

### 2. Second-Order Fictitious-Step Formula in Section 3.3.1 (`tex/interface.tex`, lines 55–59)

- **Compiled statement**: In Section 3.3.1 (`tex/interface.tex`, lines 55–59), the fictitious-step `EP-decoupling` formula for $D_{+t}D_{-t}\mathbf{P}^n_{\mathbf{j}}$ writes:
  $$\left.D_{+t}D_{-t}\mathbf{P}\right|^n_{\mathbf{j}} = \sum_{m=1}^{\mathcal{N}_p}\left(\frac{1}{\Delta t^2}+b_{1,m}\frac{1}{2\Delta t}\right)^{-1}\Big(2\mathbf{P}^n_{m,\mathbf{j}}-\mathbf{P}^{n-1}_{m,\mathbf{j}} +b_{1,m} \frac{\Delta t}{2}\mathbf{P}^{n-1}_{m,\mathbf{j}} -\Delta t^2b_{0,m}\mathbf{P}^n_{m,\mathbf{j}} + \Delta t^2\sum_{\ell}a_{m,\ell}N_{\ell}^n\mathbf{E}^n_{\mathbf{j}}\Big)-\frac{2}{\Delta t^2}\mathbf{P}^n_{\mathbf{j}}+\frac{1}{\Delta t^2}\mathbf{P}^{n-1}_{\mathbf{j}}.$$
- **Note**: Substituting the second-order explicit polarization update from Section 3.2.1 (`tex/secondOrderScheme.tex`) for $\mathbf{P}^{n+1}_{m,\mathbf{j}}$ into $D_{+t}D_{-t}\mathbf{P}^n_{\mathbf{j}} = \Delta t^{-2}\sum_{m=1}^{\mathcal{N}_p}(\mathbf{P}^{n+1}_{m,\mathbf{j}} - 2\mathbf{P}^n_{m,\mathbf{j}} + \mathbf{P}^{n-1}_{m,\mathbf{j}})$ multiplies the $\mathbf{P}^{n+1}_{m,\mathbf{j}}$ sum by $\Delta t^{-2}$. Since
  $$\left(\frac{1}{\Delta t^2}+b_{1,m}\frac{1}{2\Delta t}\right)^{-1} = \Delta t^2\left(1 + b_{1,m}\frac{\Delta t}{2}\right)^{-1},$$
  combining $\Delta t^{-2}$ with the $\Delta t^2$ factor from $(1 + b_{1,m}\Delta t / 2)^{-1}$ requires an overall prefactor of $\Delta t^{-4}$ (not $1$) in front of the $\sum_{m=1}^{\mathcal{N}_p}(\Delta t^{-2} + b_{1,m}(2\Delta t)^{-1})^{-1}(\cdots)$ sum. Without $\Delta t^{-4}$, the first sum evaluates to $\Delta t^2 \mathbf{P}^{n+1}_{\mathbf{j}}$ rather than $\Delta t^{-2}\mathbf{P}^{n+1}_{\mathbf{j}}$.
- **Formal counterexample and repair**:
  - **Counterexample**: `Papers.arxiv_2108_09519.paper_eqn_Ptt2_false` (`Papers/arxiv_2108_09519/ExamplesAndCounterexamples.lean`) instantiates the literal displayed formula on `fourLevelSampleParams.toMaxwellMLAParams` ($b_{1,0} = 0$, $b_{0,0} = 1$) with $\Delta t = 2$, $\mathbf{E}^n = 0$, $N_\ell^n = 0$, $\mathbf{P}^n_0 = \mathbf{P}^{n-1}_0 = \mathbf{e}_1$, and $\mathbf{P}^n_1 = \mathbf{P}^{n-1}_1 = 0$: the true second difference is $D_{+t}D_{-t}\mathbf{P}^n = -\mathbf{e}_1$, whereas the literal displayed formula produces $-\frac{49}{4}\mathbf{e}_1 \ne -\mathbf{e}_1$.
  - **Amended identity**: `Papers.arxiv_2108_09519.secondOrder_fictitious_Ptt` (`Papers/arxiv_2108_09519/TimeSteppingSchemes.lean`) proves the exact fictitious-step `EP-decoupling` identity with the $\Delta t^{-4}$ prefactor before the sum over $m = 1, \dots, \mathcal{N}_p$.

### 3. Fourth-Order Normal Compatibility Condition in Section 3.3.2 (`tex/interface.tex`, line 97)

- **Compiled statement**: In Section 3.3.2 (`tex/interface.tex`, lines 88 and 97), differentiating the primary normal electric-displacement jump condition four times in time yields $[\mathbf{n}\cdot(\varepsilon_0 \partial_t^4\mathbf{E} + \partial_t^4\mathbf{P})]_I = 0$, and the derived fourth-order normal compatibility condition writes:
  $$[\mathbf{n}\cdot \varepsilon_0(c^4\Delta^2 \mathbf{E} - c^2\Delta \partial_t^2\mathbf{P})]_I = 0.$$
- **Note**: Substituting the twice-differentiated Maxwell wave equation
  $$\partial_t^4\mathbf{E} = c^4\Delta^2\mathbf{E} - c^2\varepsilon_0^{-1}\Delta\partial_t^2\mathbf{P} - \varepsilon_0^{-1}\partial_t^4\mathbf{P}$$
  into $\varepsilon_0\partial_t^4\mathbf{E} + \partial_t^4\mathbf{P}$ cancels $\varepsilon_0$ against $\varepsilon_0^{-1}$ on both polarization terms, giving
  $$\varepsilon_0\partial_t^4\mathbf{E} + \partial_t^4\mathbf{P} = \varepsilon_0 c^4\Delta^2\mathbf{E} - c^2\Delta\partial_t^2\mathbf{P}.$$
  Factoring $\varepsilon_0$ outside the entire parenthesis introduces a spurious $\varepsilon_0$ multiplying $c^2\Delta\partial_t^2\mathbf{P}$ whenever $\varepsilon_L \ne \varepsilon_R$ across the interface (the same spurious factor recurs in the collected fourth-order jump system at `tex/interface.tex`, line 111, and in the fourth 3D vector jump equation of Section 3.3.2, Remark 3.1, at `tex/interface.tex`, line 126).
- **Formal counterexample and repair**:
  - **Counterexample**: `Papers.arxiv_2108_09519.paper_eqn_add_ic_2_false` (`Papers/arxiv_2108_09519/ExamplesAndCounterexamples.lean`) exhibits an interface with $\varepsilon_L = 2$, $\varepsilon_R = 1$, $c_L = c_R = 1$, $\Delta\partial_t^2\mathbf{P}_L = \Delta\partial_t^2\mathbf{P}_R = \mathbf{e}_1$, and $\Delta^2\mathbf{E}_L = \Delta^2\mathbf{E}_R = 0$, where $[\mathbf{n}\cdot(\varepsilon_0\partial_t^4\mathbf{E} + \partial_t^4\mathbf{P})]_I = 0$ holds while the literal displayed condition evaluates to $-1 \ne 0$.
  - **Amended statement and derivation**: `FourthOrderAdditionalInterfaceJump.jump_add_2` and `derivedFourthOrderInterfaceJump_of_pde` (`Papers/arxiv_2108_09519/InterfaceConditions.lean`) state and derive the exact compatibility condition $[\mathbf{n}\cdot(\varepsilon_0 c^4\Delta^2\mathbf{E} - c^2\Delta\partial_t^2\mathbf{P})]_I = 0$.

## Source & Attribution

- **Title**: *High-order accurate schemes for Maxwell's equations with nonlinear active media and material interfaces*
- **Author(s)**: Qing Xia, Jeffrey W. Banks, William D. Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman
- **Copyright**: Copyright © 2021 Qing Xia, Jeffrey W. Banks, William D. Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09519v1 (`arXiv:2108.09519v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111051 (Journal of Computational Physics)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2108_09519` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2108_09519/GoverningEquations.lean`](Papers/arxiv_2108_09519/GoverningEquations.lean):
  - Second-order nonlinear Maxwell–multi-level atomic (Maxwell–MLA) PDE–ODE system (`MaxwellMLAParams`, `IsMaxwellMLASolution`, Equations (2.1a)–(2.1c), Section 2).
  - Total atomic carrier population conservation `maxwellMLA_totalPopulation_deriv_zero`.
  - Four-level active gain medium specialization (`FourLevelActiveParams`, `FourLevelActiveParams.toMaxwellMLAParams`, column-sum conservation, and `FourLevelActiveParams.totalPopulation_deriv_zero`, Section 2, `tex/eqns.tex`).
  - Material definitions `mlaMat2Params`, `mlaMat3Params`, and `mlaMat4levelsParams` from Appendix D (`tex/materialDefinitions.tex`).
  - Two-level soliton reduction (`IsTwoLevelSolitonSystem`, `twoLevelSoliton_iff_maxwellMLA`) and asymptotic soliton profiles (`solitonE`, `solitonP`, `solitonD`, Section 4.3, `tex/soliton.tex`).
- [`Papers/arxiv_2108_09519/InterfaceConditions.lean`](Papers/arxiv_2108_09519/InterfaceConditions.lean):
  - Electromagnetic jump conditions across curved material interfaces (`PrimaryInterfaceJump`, `DerivedPrimaryInterfaceJump`, `derivedPrimaryInterfaceJump_of_pde`, Section 3.3, `tex/interface.tex`).
  - Fourth-order tangential/normal jump conditions and 3D vector-form equivalence (`FourthOrderAdditionalInterfaceJump`, `derivedFourthOrderInterfaceJump_of_pde`, `cross3_eq_zero_iff_tangentialProj_eq_zero`, `normal_add_tangentialProj_eq_zero_iff`, `ic4_iff_ic4_3d`, Section 3.3.2, Remark 3.1).
  - Invertibility of the $4 \times 4$ Cartesian interface coupling matrix in two dimensions (`cartesianInterfaceMatrix2DVertical`, `cartesianInterfaceMatrix2DVertical_det`, `cartesianInterfaceMatrix2DVertical_isUnit_det`, Appendix E, `tex/mlaInterfaceAlgorithmOrder2.tex`).
- [`Papers/arxiv_2108_09519/TimeSteppingSchemes.lean`](Papers/arxiv_2108_09519/TimeSteppingSchemes.lean):
  - Temporal difference operators (`fwdDiffT`, `bwdDiffT`, `centDiffT`, `secondDiffT`, `d2tN`, `d2ttN`, `d2tttPStar`, `d2ttttPStar`) and polynomial truncation accuracy (`centralSecondDiff_poly4_exact`, `fwdDiff_poly4_exact`, `secondOrder_fictitious_Ptt`).
  - Equivalence between the second-order predictor–corrector scheme and explicit time-step updates (`secondOrderScheme_iff_explicitUpdate`, Section 3.2.1, `tex/secondOrderScheme.tex`).
  - Exact cancellation of red higher-order derivative terms (`fourthOrderRedCancellation`) and equivalence of the fourth-order single-step HIME scheme with explicit updates (`fourthOrderScheme_iff_explicitUpdate`, Section 3.2.2, `tex/fourthOrderScheme.tex`).
- [`Papers/arxiv_2108_09519/EnergyStability.lean`](Papers/arxiv_2108_09519/EnergyStability.lean):
  - Paired-transition Maxwell–MLA formulation (`TransitionPair`, `sigmaCoeff`, `PairedMaxwellMLAParams`, `FourLevelActiveParams.toPairedParams`, Appendix B, `tex/stability.tex`).
  - Electromagnetic energy $\mathcal{E}_0(t)$, polarization–population energy $\mathcal{E}_{PN}(t)$, and total energy $\mathcal{E}(t)$ (`emEnergy`, `pnEnergy`, `totalEnergy`).
  - Gronwall exponential bound `pnEnergy_exp_bound` for $\mathcal{E}_{PN}(t)$, sharp polarization-rate estimate `totalPolarization_deriv_normSq_le`, inhomogeneous energy estimate `totalEnergy_inhomogeneous_bound`, and the main long-time $L^2$-energy stability theorem (Appendix B, Theorem 1; `maxwellMLA_longTime_energy_stability`, proving $\mathcal{E}(t) \le K_1 e^{K_2 t}$ for all $t \ge 0$).
- [`Papers/arxiv_2108_09519/ExamplesAndCounterexamples.lean`](Papers/arxiv_2108_09519/ExamplesAndCounterexamples.lean):
  - Explicit global solutions on the three-dimensional unit ball $\Omega = B_1(0) \subset \mathbb{R}^3$ (`exampleWave_isPairedSolution`, `exampleWave_isMaxwellMLASolution`).
  - Joint non-vacuity witness `maxwellMLA_longTime_energy_stability_nonvacuous` with $\mathcal{E}(0) = 2\,\mathrm{vol}(B_1(0)) > 0$.
  - Formal counterexamples `paper_eq_PtvBound_false` (Appendix B polarization-rate estimate), `paper_eqn_Ptt2_false` (Section 3.3.1 fictitious-step formula), and `paper_eqn_add_ic_2_false` (Section 3.3.2 fourth-order normal compatibility condition) (see `## Formalization Notes`).

## Scope

All mathematical definitions, lemmas, propositions, and theorems in `arXiv:2108.09519v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical benchmark simulations, grid-convergence plots, and wave-propagation figures in Section 4 (`tex/numerics.tex` and subsections) are empirical computational experiments rather than theorem statements.
