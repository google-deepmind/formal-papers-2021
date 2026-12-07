# Formalization of *A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ezzat Elokda, Saverio Bolognani, and Ashish R. Hota,
*A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk*
(`arXiv:2109.03182v1`).

## Formalization Notes

This document records discrepancies encountered while formalizing Ezzat Elokda, Saverio Bolognani,
and Ashish R. Hota, *A Dynamic Population Model of Strategic Interaction and Migration under
Epidemic Risk* (`arXiv:2109.03182v1`). Each item is backed by a compiling counterexample proved
under standard Lean axioms in `Papers/arxiv_2109_03182/Counterexamples.lean`, together with sharp
repairs in `Papers/arxiv_2109_03182/Equilibrium.lean` and
`Papers/arxiv_2109_03182/UniformEquilibrium.lean`.

### 1. Proposition 1 (`equilibrium.tex:35-58`, ``): best-response failure on zero-mass transient compartments

- **Source statement**: Proposition 1 (`equilibrium.tex:35-58`, `arXiv:2109.03182v1`) states that,
  for $\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha, c_{\mathrm{mig}} > 0$, any social state
  $(\boldsymbol{\pi}, \boldsymbol{d}) \in \Pi \times \mathcal{D}$ satisfying the five conditions
  on $\boldsymbol{d}$ and $\boldsymbol{\pi}$ across all five compartments
  $s \in \mathcal{S} = \{\mathtt{S}, \mathtt{A}, \mathtt{I}, \mathtt{R}, \mathtt{U}\}$ is a
  stationary equilibrium, i.e., satisfies both `(SE.1)` at every $(s, z) \in \mathcal{S} \times
  \mathcal{Z}$ and `(SE.2)`.
- **Note**: The proof in `appendix.tex:7-28` verifies `(SE.1)` only for the recurrent
  compartments $s \in \{\mathtt{S}, \mathtt{R}\}$. When maximum activation rewards
  $r^*_{\mathrm{act}}[s, z]$ vary across compartments — in particular, under lockdown exemptions
  for knowingly recovered agents $\mathtt{R}$ — an agent in a zero-mass transient compartment
  $\mathtt{U}$ or $\mathtt{I}$ has positive probability ($\delta_{\mathtt{U}}^{\mathtt{R}} > 0$,
  $\delta_{\mathtt{I}}^{\mathtt{R}} > 0$) of transitioning to $\mathtt{R}$ in one step, where
  lockdown penalties no longer apply. This effectively reduces the continuation discount on the
  inter-zone activation-reward gap below $\alpha$, so migrating out of a zone in
  $\mathcal{Z}^0_{\mathtt{U}}$ or $\mathcal{Z}^0_{\mathtt{I}}$ can be strictly suboptimal even
  though the threshold condition for $\mathcal{Z}^0_s$ holds.
- **Formal counterexample**: `Papers.arxiv_2109_03182.counterexample_prop1_literal` (and
  `Papers.arxiv_2109_03182.counterexample_fails_bestResponse_U_and_I`) constructs an explicit
  interior-parameter two-zone lockdown-exemption model `counterexampleModel` ($Z = 2$,
  $a_{\max} = 1$, $\beta_{\mathtt{A}} = \beta_{\mathtt{I}} = 1/2$,
  $\delta_{\mathtt{A}}^{\mathtt{I}} = \delta_{\mathtt{A}}^{\mathtt{U}} = 1/4$,
  $\delta_{\mathtt{I}}^{\mathtt{R}} = \delta_{\mathtt{U}}^{\mathtt{R}} = 1/2$, $\epsilon = 1$,
  $c_{\mathrm{mig}} = c_{\mathrm{dis}} = 1$, $\alpha = 2/3$) and a social state
  `(counterexamplePolicy, counterexampleDist)` satisfying all Section II standing assumptions
  (including the symptom-unaware symmetry of `model.tex:19`) and all five literal conditions of
  Proposition 1, yet violating `(SE.1)` at both $(\mathtt{U}, 1)$ and $(\mathtt{I}, 1)$.
- **Adjusted formulations proved**:
  1. *On-support / recurrent-compartment equilibrium*
     (`Papers.arxiv_2109_03182.EpidemicModel.prop1_onSupport_equilibrium`): under Proposition 1's
     conditions on $\{\mathtt{S}, \mathtt{R}\}$, `(SE.2)` holds and `(SE.1)` holds at every
     $(s, z) \in \{\mathtt{S}, \mathtt{R}\} \times \mathcal{Z}$ — hence at every state in the
     support of $\boldsymbol{d}$, matching the exact scope proved in `appendix.tex`.
  2. *Completion to a full stationary equilibrium*
     (`Papers.arxiv_2109_03182.EpidemicModel.exists_stationaryEquilibrium_agreeing_on_SR`): every
     social state satisfying Proposition 1's conditions on $\{\mathtt{S}, \mathtt{R}\}$ extends to
     a full stationary equilibrium (satisfying `(SE.1)` on all five compartments and `(SE.2)`) by
     adjusting $\boldsymbol{\pi}$ only on the zero-mass transient states
     $\{\mathtt{A}, \mathtt{I}, \mathtt{U}\} \times \mathcal{Z}$.
  3. *Literal Proposition 1 under compartment-uniform rewards*
     (`Papers.arxiv_2109_03182.EpidemicModel.prop1_full_of_uniform_maxActReward`): if
     $r^*_{\mathrm{act}}[s, z] = r^*_{\mathrm{act}}[\mathtt{R}, z]$ for all $s, z$, then the
     literal five conditions imply a full stationary equilibrium across all five compartments.

### 2. Symptom-unaware policy restriction (`model.tex:19`) vs. full-state `(SE.1)` (`equilibrium.tex:20`, Theorem 1 at `equilibrium.tex:27-29`)

- **Source statement**: Section II.B (`model.tex:17-19`, `arXiv:2109.03182v1`) defines $\Pi$ as the
  set of Markovian policies $\pi: \mathcal{S} \times \mathcal{Z} \to \Delta(\mathcal{A} \times
  \mathcal{Z})$, then adds that agents who have never shown symptoms act identically:
  $\pi[\cdot \mid \mathtt{S}, z] = \pi[\cdot \mid \mathtt{A}, z] = \pi[\cdot \mid \mathtt{U}, z]$.
  Definition 2 (`equilibrium.tex:17-23`) requires `(SE.1)` for all $(s, z) \in \mathcal{S} \times
  \mathcal{Z}$, and Theorem 1 (`equilibrium.tex:27-29`) asserts existence of a stationary
  equilibrium.
- **Note**: Imposing the symptom-unaware equality constraint simultaneously with the
  full-state best-response condition `(SE.1)` on all five compartments can be infeasible. Because
  $\mathtt{S}$ remains in $\mathtt{S}$ at any disease-free stationary distribution whereas
  $\mathtt{U}$ transitions to $\mathtt{R}$ at rate $\delta_{\mathtt{U}}^{\mathtt{R}} > 0$, their
  optimal migration decisions in Zone 1 can strictly conflict under lockdown exemptions for
  $\mathtt{R}$.
- **Formal counterexample**:
  `Papers.arxiv_2109_03182.counterexample_symptomUnaware_no_stationaryEquilibrium` (proved via
  `Papers.arxiv_2109_03182.counterexampleModel_not_symptomUnaware_stationaryEquilibrium`) shows
  that on `counterexampleModel`, every full stationary equilibrium forces
  $\boldsymbol{\pi}[(0, 0) \mid \mathtt{S}, 1] = 1$ and
  $\boldsymbol{\pi}[(0, 0) \mid \mathtt{U}, 1] = 0$, so no stationary equilibrium lies in
  `symptomUnawarePolicySet`.
- **Resolution**: Theorem 1 holds unconditionally on the full Markovian policy space $\Pi$
  (`policySet`, `Papers.arxiv_2109_03182.EpidemicModel.exists_stationaryEquilibrium`). If
  symptom-unaware policies are required, equilibrium optimality `(SE.1)` holds on the recurrent
  support $\{\mathtt{S}, \mathtt{R}\} \times \mathcal{Z}$ as established by
  `prop1_onSupport_equilibrium` (satisfied, for instance, by
  `counterexamplePolicy ∈ symptomUnawarePolicySet`).

## Source & Attribution

- **Title**: *A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk*
- **Author(s)**: Ezzat Elokda, Saverio Bolognani, Ashish R. Hota
- **Copyright**: Copyright © 2021 Ezzat Elokda, Saverio Bolognani, Ashish R. Hota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03182 (`arXiv:2109.03182v1`); DOI: https://doi.org/10.1109/CDC45484.2021.9683739; 2021 60th IEEE Conference on Decision and Control (CDC), 2085 - 2091
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), using canonical shared carriers (`GameTheory.scaledSimplex`,
`GameTheory.bestRespSimplex`, `GameTheory.kakutani_fixed_point`, `Matrix.rowStochastic`).

Every compiled mathematical definition, proposition, theorem, and analytical claim in Sections II–V
and the Appendix of `arXiv:2109.03182v1` is formalized:

- **Section II (`model.tex`)**: augmented SAIR compartments
  $\mathcal{S} = \{\mathtt{S}, \mathtt{A}, \mathtt{I}, \mathtt{R}, \mathtt{U}\}$, spatial zones
  $\mathcal{Z}$, activation degrees $\mathcal{A}$, state distributions $\mathcal{D}$, Markovian
  policies $\Pi$, activity masses and encounter probabilities, row-stochastic transition matrix
  $P(\pi, d)$, rewards, invertibility of $I - \alpha P(\pi, d)$, Bellman value function $V(\pi, d)$
  and its continuity, and single-stage deviation Q-function $Q$.
- **Section III (`equilibrium.tex`) and Appendix (`appendix.tex`)**:
  - Definition 1 (`bestResponse`) and Definition 2 (`IsStationaryEquilibrium`).
  - Theorem 1 (`exists_stationaryEquilibrium`): existence of a stationary equilibrium on
    $\Pi \times \mathcal{D}$, proved directly via Kakutani's fixed-point theorem.
  - Extinction of transient compartments $\mathtt{A}, \mathtt{I}, \mathtt{U}$ in any stationary
    distribution (`stationaryDist_transient_eq_zero`).
  - Proposition 1 (`pro:characterizationeq`): because the literal statement across all five
    compartments fails on zero-mass transient states under compartment-dependent lockdowns (see
    `## Formalization Notes` and `Counterexamples.lean`), we formalize both the counterexample
    (`counterexample_prop1_literal`) and three adjusted formulations: on-support / $\{\mathtt{S},
    \mathtt{R}\}$ equilibrium matching `appendix.tex` (`prop1_onSupport_equilibrium`), completion
    to a full stationary equilibrium (`exists_stationaryEquilibrium_agreeing_on_SR`), and the
    literal five-compartment result when $r^*_{\mathrm{act}}[s, z]$ is compartment-uniform
    (`prop1_full_of_uniform_maxActReward`).
  - Dominant activation strategies $\mathcal{A}^*_{\mathtt{R}, z}$ for knowingly recovered agents
    (`recovered_qFn_act_le`, `recovered_bestResponse_zero_outside_optActSet`).
- **Section IV (`dynamics.tex`)**: coupled state/policy dynamics, logit perturbed best response
  $\tilde{\pi}$ (positivity, simplex invariance, uniformity at $\lambda = 0$, strict payoff
  monotonicity, convergence as $\lambda \to \infty$ to an exact best response), and inertial
  policy update $\pi^+ = (1 - \eta)\pi + \eta\tilde{\pi}$.
- **Section V (`simulations.tex`) & Section VI (`conclusion.tex`)**: the exact analytical
  calculation for the two-zone strategic migration parameters in Section V.B footnote 4
  (`twoZoneMigrationModel_sus_migZone`) is verified; the remaining empirical simulation plots in
  Section V and prose conclusions in Section VI contain no additional mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_03182.lean` | Umbrella re-exporting all modules |
| `Papers/arxiv_2109_03182/Model.lean` | Augmented SAIR model, transition kernel, row-stochasticity, rewards, continuity |
| `Papers/arxiv_2109_03182/Bellman.lean` | $(I - \alpha P)^{-1}$, Bellman equation, $Q$-function, Defs. 1–2, Theorem 1 |
| `Papers/arxiv_2109_03182/Equilibrium.lean` | Transient extinction, Prop. 1 repairs (on-support & completion), dominant strategies for $\mathtt{R}$ |
| `Papers/arxiv_2109_03182/UniformEquilibrium.lean` | Literal Prop. 1 under compartment-uniform $r^*_{\mathrm{act}}$ |
| `Papers/arxiv_2109_03182/Dynamics.lean` | Logit perturbed best response, $\lambda \to \infty$ limit, inertial update, §V.B two-zone check |
| `Papers/arxiv_2109_03182/Counterexamples.lean` | Counterexamples for `## Formalization Notes` and joint non-vacuity witness |
| `## Formalization Notes` | Documented discrepancies, counterexamples, and adjusted formulations |

## Key Declarations

- `Papers.arxiv_2109_03182.EpidemicModel.isUnit_one_sub_alpha_transMatrix` /
  `Papers.arxiv_2109_03182.isUnit_one_sub_smul_rowStochastic`
- `Papers.arxiv_2109_03182.EpidemicModel.valueFn_eq_bellman`,
  `Papers.arxiv_2109_03182.EpidemicModel.eq_valueFn_of_bellman`,
  `Papers.arxiv_2109_03182.EpidemicModel.continuousOn_valueFn_coord`
- `Papers.arxiv_2109_03182.EpidemicModel.exists_stationaryEquilibrium` (Theorem 1)
- `Papers.arxiv_2109_03182.EpidemicModel.stationaryDist_transient_eq_zero`
- `Papers.arxiv_2109_03182.EpidemicModel.prop1_onSupport_equilibrium` (Proposition 1, Repair 1)
- `Papers.arxiv_2109_03182.EpidemicModel.exists_stationaryEquilibrium_agreeing_on_SR` (Proposition 1, Repair 2)
- `Papers.arxiv_2109_03182.EpidemicModel.prop1_full_of_uniform_maxActReward` (Proposition 1, Repair 3)
- `Papers.arxiv_2109_03182.EpidemicModel.recovered_qFn_act_le`,
  `Papers.arxiv_2109_03182.EpidemicModel.recovered_bestResponse_zero_outside_optActSet`
- `Papers.arxiv_2109_03182.EpidemicModel.logitChoice_zero`,
  `Papers.arxiv_2109_03182.EpidemicModel.logitChoice_lt_of_qFn_lt`,
  `Papers.arxiv_2109_03182.EpidemicModel.tendsto_logitChoice_atTop`,
  `Papers.arxiv_2109_03182.EpidemicModel.logitLimit_mem_bestResponse`
- `Papers.arxiv_2109_03182.twoZoneMigrationModel_sus_migZone`
- `Papers.arxiv_2109_03182.counterexample_prop1_literal`,
  `Papers.arxiv_2109_03182.counterexample_symptomUnaware_no_stationaryEquilibrium`,
  `Papers.arxiv_2109_03182.nonvacuity_model_and_stationaryEquilibrium`
