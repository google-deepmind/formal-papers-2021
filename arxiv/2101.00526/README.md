# Analysis of Some Epidemic Models in Complex Networks and Isolation Strategies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, compartmental differential equations,
complex-network degree distributions, discrete-time SIS/SIRS dynamical systems, spectral
extinction thresholds, and network-isolation results in Carlos Rodriguez Lucatero, *Analysis of
some Epidemic Models in complex networks and some ideas about isolation strategies*
(`arXiv:2101.00526v1`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing Carlos Rodriguez
Lucatero, *Analysis of some Epidemic Models in complex networks and some ideas about isolation
strategies* (`arXiv:2101.00526v1`, `SpreadIsolCRL.tex`), together with their machine-checked
counterexamples and amended theorems in `Papers.arxiv_2101_00526`.

### 1. Omitted Broadcast Probability Factor $r$ in Homogeneous Fast-Extinction Threshold (Corollary 3.7)

- **Source location**: `SpreadIsolCRL.tex`, lines 387–391, Corollary 3.7
  (, `arXiv:2101.00526v1`).
- **Note**: Corollary 3.7 assumes homogeneous node parameters $\delta_i = \delta$,
  $r_i = r$, and $\gamma_i = \gamma$ for all $i$ together with a symmetric binary link matrix
  $B = [\beta_{ij}]$, and states the fast-extinction condition as
  $$\frac{\gamma}{\delta(\gamma + \delta)} \lambda_{1,B} < 1.$$
  By Definition 3.5 (, lines 367–378), the off-diagonal entries of the system
  survival matrix $S$ are $r_j \beta_{ji} \frac{\gamma_i}{\gamma_i + \delta_i}$, so under the
  hypotheses of Corollary 3.7 the matrix specializes to
  $$S = (1 - \delta) I + \frac{r \gamma}{\gamma + \delta} B$$
  (`survivalMatrix_homogeneousChakrabartiSIS`), with leading eigenvalue
  $$\lambda_{1,S} = (1 - \delta) + \frac{r \gamma}{\gamma + \delta} \lambda_{1,B}$$
  (`survivabilityScore_homogeneousChakrabartiSIS`). Consequently, the survivability criterion
  $|\lambda_{1,S}| < 1$ of Theorem 3.6 is equivalent to
  $$\frac{r \gamma}{\delta(\gamma + \delta)} \lambda_{1,B} < 1$$
  (`survivabilityScore_homogeneous_lt_one_iff`), which retains the broadcast probability factor
  $r$ in the numerator and specializes to the printed expression when $r = 1$
  (`survivabilityScore_homogeneous_one_lt_one_iff`).
- **Counterexamples on connected networks**:
  1. `Papers.arxiv_2101_00526.k3_homogeneous_omitted_r_counterexample`
     (`ChakrabartiSIS.lean`): on the connected undirected graph $K_3$ ($\lambda_{1,B} = 2$) with
     $r = 1/10$, $\delta = 1/2$, and $\gamma = 1/2$, all parameter and Markov transition bounds
     hold, $s = 3/5 < 1$, and global exponential fast extinction holds for every initial
     probability distribution, whereas $\frac{\gamma}{\delta(\gamma+\delta)} \lambda_{1,B} = 2 \not< 1$.
  2. `Papers.arxiv_2101_00526.torusLattice4_homogeneous_omitted_r_counterexample`
     (`IsolationStrategies.lean`): on the 9-vertex connected 4-regular Lattice-4 torus
     `torusLattice4 3 3` ($\lambda_{1,B} = 4$) with $r = 1/10$, $\delta = 1/2$, and
     $\gamma = 1/2$, all parameter and Markov transition bounds hold, $s = 7/10 < 1$, and global
     exponential fast extinction holds for every initial probability distribution, whereas
     $\frac{\gamma}{\delta(\gamma+\delta)} \lambda_{1,B} = 4 \not< 1$.
- **Amended theorems**: `survivabilityScore_homogeneous_lt_one_iff` and
  `homogeneous_fast_extinction_of_threshold_lt_one` in `ChakrabartiSIS.lean`.

### 2. Small-Timestep Markov Stay Bound in Discrete SIS Recurrence and Fast Extinction (Equation 11 & Theorem 3.6)

- **Source location**: `SpreadIsolCRL.tex`, lines 331, 356–362, and 380–382, Equations
  (10)–(11) (, ) and Theorem 3.6 (,
  `arXiv:2101.00526v1`).
- **Note**: The introductory discussion on line 331 notes that Chakrabarti et al. formulate
  the discrete SIS process for small timesteps $\Delta t \to 0$, where per-step failure $\delta_i$
  and infection $1 - \zeta_i(t)$ from the susceptible state (`No Info`, Figure 8,
  ) act as mutually
  exclusive transitions leaving stay probability $\zeta_i(t) - \delta_i$ in Equation (11). However,
  Equations (10)–(11) and Theorem 3.6 state fast extinction for discrete parameters
  $r_i, \beta_{ij} \in [0, 1]$, $\delta_i \in (0, 1]$, and $\gamma_i \in [0, 1]$ with
  $s = |\lambda_{1,S}| < 1$ without recording an explicit upper bound on $\delta_i$ (and subsequent
  simulation captions, e.g. line 445 with $\delta = 0.5 + \Delta, \beta = 0.4$ on Lattice-4, choose
  finite parameters outside the small-$\Delta t$ stay regime). The one-step map preserves the
  3-state probability simplex across all node probability distributions if and only if
  $$\forall i,\quad \delta_i \le \prod_{j=1}^N (1 - r_j \beta_{ji})$$
  (`ChakrabartiSIS.IsMarkovStep`, proved equivalent to simplex invariance in
  `ChakrabartiSIS.forall_step_isProb_iff`). When neither `ChakrabartiSIS.IsMarkovStep` nor
  trajectory-level simplex invariance holds, valid initial probability states can acquire
  $q_i(1) < 0$ and diverge even when $s < 1$.
- **Counterexample**: `Papers.arxiv_2101_00526.k5_non_markov_divergence_counterexample`
  (`ChakrabartiSIS.lean`): on the connected simple graph $K_5$ with $r = 1$, $\delta = 9/10$,
  $\gamma = 1/10$, and valid initial probability distribution $p_i(0) = q_i(0) = 1/2$, all
  parameters lie strictly in $(0, 1]$ and the survivability score is $s = 1/2 < 1$, yet at step 1
  the state exits the probability simplex ($q_i(1) = -67/160 < 0$) and the expected carrier sum
  $\widehat{C}(t) = \sum_i p_i(t)$ diverges to $-\infty$ rather than converging to $0$.
- **Amended theorems**: `ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one` (proving
  global exponential decay of $\widehat{C}(t)$ from every initial probability state under
  `ChakrabartiSIS.IsMarkovStep` and $s < 1$) and `ChakrabartiSIS.fast_extinction_of_orbit_isProb`
  (proving global exponential decay along any trajectory remaining in the probability simplex when
  $\delta_i + \gamma_i < 2$ and $s < 1$) in `ChakrabartiSIS.lean`.

## Source & Attribution

- **Title**: *Analysis of some Epidemic Models in complex networks and some ideas about isolation strategies*
- **Author(s)**: Carlos Rodriguez Lucatero
- **Copyright**: Copyright © 2021 Carlos Rodriguez Lucatero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00526 (`arXiv:2101.00526v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, and theorems in `Papers.arxiv_2101_00526` are verified in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems and
zero open-conjecture hypotheses.

- **Formalized mathematical content**: Every mathematical definition, differential/difference
  equation system, theorem, and corollary in `SpreadIsolCRL.tex` (`arXiv:2101.00526v1`), together
  with the spectral graph theory underlying the topological isolation proposals in Section 4
  (edge-removal monotonicity, Hamiltonian-cycle and Hamiltonian-path spectral optimality,
  empirical second-moment and hub-degree spectral lower bounds, and Lattice-4 reconfiguration
  thresholds).
- **Narrative and numerical simulation plots**: Historical background in Sections 1–2, empirical
  MATLAB trajectory plots (Figures 2–3, 9–12, and 14–15, together with sample network
  visualizations in Figures 4–7), and algorithmic heuristics for NP-hard Hamiltonian-cycle
  approximation in Section 4 are computational/expository illustrations; the exact ODE/discrete
  equations, equilibria, conservation/decoupling identities, and spectral threshold comparisons
  that govern those regimes are proved analytically across the modules below.
- **Statement discrepancies**: Two statement discrepancies in `arXiv:2101.00526v1` (the
  small-timestep Markov stay condition in Theorem 3.6 / Equation (11), and the omitted broadcast
  probability factor $r$ in Corollary 3.7) are documented with machine-checked counterexamples and
  repaired characterizations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`SpreadIsolCRL.tex`, `arXiv:2101.00526v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 & Subsection 2.1 (, , Eqs. 1–5) | `Papers/arxiv_2101_00526/CompartmentalODE.lean` | Exponential infective survival $P(t) = e^{-\gamma t}$ and mean waiting time $\int_0^\infty e^{-\gamma t}\,dt = 1/\gamma$; forward-time ($t \ge 0$) epidemic SIR, vital-dynamics endemic SIR, and epidemic SIS ODEs; normalized $(s, i)$ equivalences, Kermack–McKendrick conserved integral, endemic equilibrium threshold $1 < \beta / (\gamma + \mu)$, closed-form supercritical and subcritical logistic SIS trajectories across all initial levels $I_0 > 0$, and subcritical extinction. |
| Section 3 (, Definitions 3.1–3.4) | `Papers/arxiv_2101_00526/NetworkTopologies.lean` | Empirical degree law `degreeFraction` and handshaking mean degree; power-law distributions ($2 < \gamma < 3$) with finite first moment, divergent second moment, and discrete Zeta witness; binomial degree law bridged to `SimpleGraph.binomialRandom`; exponential kernel and normalized PMF; connected 4-regular `IsLattice4Graph` networks and 2D discrete tori `torusLattice4 m ℓ` ($\rho(A) = 4$ for $m, \ell \ge 3$). |
| Subsection 3.1 (Eqs. 9–11, Definition 3.5, Theorem 3.6, Corollary 3.7) | `Papers/arxiv_2101_00526/ChakrabartiSIS.lean` | 3-state nonlinear network SIS dynamics (`ChakrabartiSIS`, `SISNodeState`); exact simplex-invariance equivalence (`ChakrabartiSIS.forall_step_isProb_iff`); decoupled operational probability `orbit_up_prob_eq`; survival matrix $S$, Perron survivability score $s = \lvert\lambda_{1,S}\rvert$, and global exponential fast extinction for $s < 1$; homogeneous graph threshold $(r\gamma / (\delta(\gamma+\delta)))\lambda_{1,B} < 1$; $K_3$ and $K_5$ counterexamples. |
| Subsection 3.1 (Figure 13 , Eqs. 12–14, discrete SIRS warning/vaccine model) | `Papers/arxiv_2101_00526/DiscreteSIRS.lean` | 4-state nonlinear network SIRS dynamics (`DiscreteSIRS`, `SIRSNodeState`) with warning/vaccination fraction $1 - \nu_i$ and waning rate $\chi_i$; exact 4-state simplex-invariance characterization; operational probability decoupling; reduction to `ChakrabartiSIS` at $\nu = 1$; spectral monotonicity vs. SIS; global exponential fast extinction; complete vaccine eradication at $\nu = 0$; 9-node `K_9 → torusLattice4 3 3` SIRS isolation theorem. |
| Section 4 (, spectral isolation strategies) | `Papers/arxiv_2101_00526/IsolationStrategies.lean` | Link-attenuation and edge-removal ($H \le G$ and $H < G$) survivability monotonicity; Hamiltonian-cycle ($\lambda_{1,B} = 2$, optimal on minimum degree $\ge 2$) and Hamiltonian-path ($2\cos(\pi/(\lvert V\rvert+1)) < 2$) spanning subgraphs; second-moment ($\sum_k k^2 P_G(k) \le \lambda_{1,B}^2$) and hub-degree ($\sqrt{d(u)} \le \lambda_{1,B}$) bounds vs. Lattice-4 reconfiguration; `lattice4_isolation_fast_extinction` and 9-node `ZMod 3 × ZMod 3` witnesses. |
| Umbrella export | `Papers/arxiv_2101_00526.lean` | Re-exports all five modules under `namespace Papers.arxiv_2101_00526`. |
