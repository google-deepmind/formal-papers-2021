# Dynamical systems on hypergraphs (`arXiv:2104.01973v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timoteo Carletti and Duccio Fanelli, *Dynamical systems on hypergraphs* (`arXiv:2104.01973v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two statement discrepancies in the compiled source `CarlettiFanelli.tex` (`arXiv:2104.01973v1`) were identified during formalization and verified with compiling counterexamples and exact repairs in [`Papers/arxiv_2104_01973/Errata.lean`](Papers/arxiv_2104_01973/Errata.lean).

### 1. Diagonal Entries of $\mathbf{D}$ versus $\mathbf{e}\Phi\mathbf{e}^\top$ (`CarlettiFanelli.tex:156-161`, `\eqref{eq:matrixD}`, and `179-180`, ``)

- **Source statement**: Section 2.2 introduces $\mathbf{D} = \mathbf{e}\Phi\mathbf{e}^\top$ with diagonal entries defined as $D_{ii} = \varphi(1)$ (`\eqref{eq:matrixD}`), and Remark (``) states that $D_{ii} = (\mathbf{e}\Phi\mathbf{e}^\top)_{ii} = \varphi(1) A_{ii}$ when the hypergraph includes singleton loops $\{v_i\}$.
- **Note**: For any hypergraph containing both singleton loops $\{v_i\}$ and at least one non-singleton hyperedge $E_\alpha \ni v_i$ (such as a pairwise edge $\{v_0, v_1\}$), the matrix product entry $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii}$ equals $\sum_{\alpha : v_i \in E_\alpha} \varphi(|E_\alpha|)$, which adds $\varphi(|E_\alpha|)$ for every non-singleton hyperedge incident to $v_i$. Hence $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii} \neq \varphi(1)$ and $D_{ii} = \varphi(1) \neq \varphi(1) A_{ii}$ whenever $\varphi(|E_\alpha|) \neq 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2104_01973.erratum_matrixD_diag_counterexample` constructs the concrete $2$-vertex hypergraph `pairwiseLoopHypergraph` with edges $\{\{0\}, \{1\}, \{0, 1\}\}$ and constant weight $\varphi \equiv 1$, proving $D_{00} = 1$ whereas $(\mathbf{e}\Phi\mathbf{e}^\top)_{00} = 2$ and $\varphi(1) A_{00} = 2$.
  - `Papers.arxiv_2104_01973.erratum_matrixD_repair` establishes the exact difference $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii} - D_{ii} = \left(\sum_{\alpha : v_i \in E_\alpha} \varphi(|E_\alpha|)\right) - \varphi(1)$, and `Papers.arxiv_2104_01973.erratum_combHyperLaplacian_invariant` confirms that the combinatorial higher-order Laplacian $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$ is completely invariant under either diagonal convention because diagonal entries cancel in $D_{ij} - (\sum_k D_{ik})\delta_{ij}$.

### 2. Missing $y^*$ Factor in the Trace of $\mathbf{J}^{(\alpha)}$ (`CarlettiFanelli.tex:319`)

- **Source statement**: For the linearized Volterra eigenmode matrix
  $$\mathbf{J}^{(\alpha)} = \begin{pmatrix} 0 & c_1 x^* \\ -c_2 y^* & -s y^* \end{pmatrix} + \Lambda^{(\alpha)} \begin{pmatrix} a c_1 y^* & (1 - a) c_1 x^* \\ -c_2 y^* & -s y^* \end{pmatrix}$$
  in `\eqref{eq:VoltnospaceHG2lin}`, line 319 prints $\mathrm{tr}\,\mathbf{J}^{(\alpha)} = -s y^* + \Lambda^{(\alpha)}(-s + a c_1)$.
- **Note**: The $(2,2)$ entry of $\mathbf{J}_2$ is $-s y^*$, not $-s$, so the coefficient multiplying $\Lambda^{(\alpha)}$ in $\mathrm{tr}\,\mathbf{J}^{(\alpha)}$ is $-s y^* + a c_1 y^* = y^*(-s + a c_1)$ rather than $-s + a c_1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2104_01973.erratum_volterraTrace_counterexample` evaluates both expressions at the paper's benchmark ecological parameters ($c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2$, giving $x^* = 3/52, y^* = 1/4$), team-hunting parameter $a = 0 \in [0, 1]$, and Laplacian eigenvalue $\Lambda = -1 \in [-2, 0]$, showing that the true trace is $0$ whereas the printed formula gives $3/4$.
  - `Papers.arxiv_2104_01973.volterraModeMatrix_trace_repair` proves the exact identity $\mathrm{tr}\,\mathbf{J}^{(\alpha)} = -s y^* + \Lambda^{(\alpha)}(-s y^* + a c_1 y^*)$.

## Source & Attribution

- **Title**: *Dynamical systems on hypergraphs*
- **Author(s)**: Timoteo Carletti, Duccio Fanelli
- **Copyright**: Copyright © 2021 Timoteo Carletti, Duccio Fanelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01973 (`arXiv:2104.01973v1`); arXiv cond-mat.stat-mech (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical constructions, equations, spectral bounds, linearizations, stability/instability criteria, and model instantiations in `CarlettiFanelli.tex` (`arXiv:2104.01973v1`) under standard Lean axioms:

- **Hypergraph Operators & Limiting Reductions** (`HypergraphOperators.lean`): incidence matrix $\mathbf{e}$, hyper-adjacency matrix $\mathbf{A} = \mathbf{e}\mathbf{e}^\top$, hyperedge intersection matrix $\mathbf{C} = \mathbf{e}^\top\mathbf{e}$, singleton-loop augmentation, size-biased weighted adjacency matrix $\mathbf{D}$ with $D_{ii} = \varphi(1)$, weighted node degree $d_i = \sum_j D_{ij}$, combinatorial higher-order Laplacian $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$, normalized consensus Laplacian $\mathcal{L}_{ij} = D_{ij}/d_i - \delta_{ij}$, random-walk transition and Laplacian matrices, power-law size bias $\varphi(c) = c^\sigma$ ($\sigma \in \{1, -1, 0\}$), isolated-system (``) and pairwise-network (``) limits, and exact reduction of $-\mathbf{L}^H$ to `SimpleGraph.lapMatrix` for $2$-uniform hypergraphs with $\varphi \equiv 1$.
- **Spectral Theory of Higher-Order Laplacians** (`SpectralLaplacian.lean`): symmetry, zero row-sums, quadratic forms, and negative semidefiniteness of $\mathbf{L}^H$ and $\mathcal{L}^{\mathit{sym}} = \mathbf{d}^{-1/2}\mathbf{L}^H\mathbf{d}^{-1/2}$, similarity $\mathcal{L} = \mathbf{d}^{-1}\mathbf{L}^H = \mathbf{d}^{-1/2}\mathcal{L}^{\mathit{sym}}\mathbf{d}^{1/2}$, eigenbasis transfer, characteristic polynomial equality, and spectral confinement $-2 \le \Lambda^{(\alpha)} \le 0$ (Footnote 2).
- **High-Order and Diffusive-Like Coupled Dynamics** (`CoupledDynamics.lean`): normalized hyperedge-sum and weighted-adjacency high-order coupled ODEs (`\eqref{eq:sysnhg}`, `\eqref{eq:sysnhg2}`), diffusive-like hypergraph-coupled ODEs (`\eqref{eq:maineq}`), homogeneous solution invariance (`\eqref{eq:homsol}`), diagonal chain rule $\mathbf{J} = \mathbf{J}_1 + \mathbf{J}_2$, Fréchet linearizations (`\eqref{eq:finalEq}`, `\eqref{eq:finalEq2}`, `\eqref{eq:GLHGlin}`), Kronecker product representation, and eigenmode projections (`\eqref{eq:finalEqalpha}`, `\eqref{eq:GLHGlinalpha}`).
- **Generalized Volterra Predator–Prey Application** (`VolterraHypergraph.lean`): uncoupled Volterra model (`\eqref{eq:Voltnospace}`), coexistence equilibrium $(x^*, y^*) = (\frac{c_1 r - s d}{c_1 c_2}, \frac{d}{c_1})$ and predator-free equilibrium $(0, r/s)$, higher-order coupled Volterra formulations (`\eqref{eq:VoltnospaceHG}`, `\eqref{eq:VoltnospaceHG2}`), linearized eigenmode Jacobian $\mathbf{J}^{(\alpha)}$ (`\eqref{eq:VoltnospaceHG2lin}`), determinant and corrected trace formulas, $2 \times 2$ Routh–Hurwitz instability equivalence (`\eqref{eq:instab}`), uncoupled mode stability at $\Lambda = 0$, predator-free spectrum, and a concrete $2$-vertex hypergraph Turing-like instability witness at the paper's benchmark parameters ($c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2, a = 1/2, \sigma = 1.5$).
- **Turing Instability & Brusselator Model** (`TuringBrusselator.lean`): two-species reaction-diffusion equations (`\eqref{eq:glodyn}`), simple-graph Laplacian limit, quadratic dispersion relation (`\eqref{eq:reldisp}`), Routh–Hurwitz instability criterion, Brusselator equilibrium $(1, b/c)$, Fréchet Jacobian $\mathbf{J}_0$, homogeneous stability for $c > 0, b < c + 1$, and a concrete $4$-vertex uniform hypergraph Turing instability witness at the benchmark parameters ($b = 4, c = 6, D_u = 0.02, D_v = 0.17, \sigma = 1.5$).
- **Numerical Simulations**: Figures 1–3 in `CarlettiFanelli.tex` present numerical ODE time-integration trajectories and sampled random-attachment dispersion curves; the formalization proves the exact analytical dispersion relations, stability/instability thresholds, and concrete finite-hypergraph witnesses underlying those regimes.

## Module Map

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2104_01973.lean`](Papers/arxiv_2104_01973/) | Root module re-exporting all formalization components. |
| [`Papers/arxiv_2104_01973/HypergraphOperators.lean`](Papers/arxiv_2104_01973/HypergraphOperators.lean) | Incidence, adjacency, hyperedge intersection, weighted adjacency $\mathbf{D}$, Laplacians $\mathbf{L}^H, \mathcal{L}$, and graph limits. |
| [`Papers/arxiv_2104_01973/SpectralLaplacian.lean`](Papers/arxiv_2104_01973/SpectralLaplacian.lean) | Quadratic forms, negative semidefiniteness, similarity $\mathcal{L} \sim \mathcal{L}^{\mathit{sym}}$, and eigenvalue bounds $[-2, 0]$. |
| [`Papers/arxiv_2104_01973/CoupledDynamics.lean`](Papers/arxiv_2104_01973/CoupledDynamics.lean) | High-order and diffusive-like coupled ODEs, homogeneous invariance, Fréchet linearizations, and modal projections. |
| [`Papers/arxiv_2104_01973/VolterraHypergraph.lean`](Papers/arxiv_2104_01973/VolterraHypergraph.lean) | Higher-order Volterra predator–prey system, equilibria, eigenmode stability, and benchmark pattern-formation witness. |
| [`Papers/arxiv_2104_01973/TuringBrusselator.lean`](Papers/arxiv_2104_01973/TuringBrusselator.lean) | Two-species hypergraph reaction-diffusion, dispersion relation, and Brusselator Turing instability witness. |
| [`Papers/arxiv_2104_01973/Errata.lean`](Papers/arxiv_2104_01973/Errata.lean) | Counterexamples and adjusted formulations for two minor formula discrepancies in `arXiv:2104.01973v1`. |
| `## Formalization Notes` | Summary of the two verified statement discrepancies and their repairs. |
