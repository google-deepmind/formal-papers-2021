# The Impact of Vaccine Hesitancy on Epidemic Spreading (`arXiv:2109.14000v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the grouped $\mathrm{SIRS}\text{-}V_\kappa$ compartmental epidemic model
with vaccine confidence $\kappa$, forward invariance of the admissible state simplex $\mathcal{S}$,
existence and uniqueness of disease-free and endemic equilibria, reproduction numbers, and global
asymptotic stability of the disease-free equilibrium.

## Formalization Notes

Formalized source: C. H. Leung, María E. Gibbs, and Philip E. Paré, *"The Impact of Vaccine
Hesitancy on Epidemic Spreading"*, `arXiv:2109.14000v1` (staged LaTeX e-print
`main.tex`, submitted 2021-09-28).

### 1. Time-domain lower bound in Lemma II.2 ($t \ge 0$ versus $t \ge t_0$)

- **Source location**: `main.tex`, Section II, Lemma II.2
  (line 810) and its proof at lines 814–823 (`arXiv:2109.14000v1`).
- **Note**: Assumption 1 (line 775) specifies initial conditions
  at an arbitrary initial time $t_0 \in \mathbb{R}$, namely $S(t_0), I(t_0), R(t_0) \in [0, 1]$,
  $V(t_0) \in [0, \underline{\kappa}]$, and $S(t_0) + I(t_0) + R(t_0) + V(t_0) = 1$, and both the
  introductory sentence at line 803 and Lemma II.1 (line 785) state their
  invariance conclusions for all $t \ge t_0$. In Lemma II.2 (line 810), however, the conclusion
  $S(t), I(t), R(t), V(t) \in [0, 1]$ and $S(t) + I(t) + R(t) + V(t) = 1$ is written for all
  $t \ge 0$ rather than all $t \ge t_0$. While total population conservation
  $S(t) + I(t) + R(t) + V(t) = 1$ holds for all $t$ on which the solution exists, nonnegativity of
  the compartments is a forward-in-time property ($t \ge t_0$) and need not hold on $[0, t_0)$ when
  $t_0 > 0$.
- **Closed-form counterexample**: Take positive parameters
  $(\beta, \gamma, \rho, \kappa, \omega) = (1, 1, 1, 1/2, 1) \in (0, \infty)^5$, initial time
  $t_0 = 1$, and initial state $(0, 0, 1/2, 1/2) \in \mathcal{S}$ at $t_0 = 1$. The smooth curve
  $$z(t) = \left(\frac{1 - e^{1-t}}{2},\; 0,\; \frac{e^{1-t}}{2},\; \frac{1}{2}\right) \in \mathbb{R}^4$$
  solves the grouped $\mathrm{SIRS}\text{-}V_\kappa$ ODE system for all $t \in \mathbb{R}$ and
  satisfies Assumption 1 at $t_0 = 1$ (since $z(1) = (0, 0, 1/2, 1/2) \in \mathcal{S}$ with
  $\underline{\kappa} = 1/2$), yet at $t = 0 \ge 0$ its susceptible component is
  $S(0) = (1 - e)/2 < 0 \notin [0, 1]$. This counterexample is verified in Lean as
  `Papers.arxiv_2109_14000.lemma_2_2_t_ge_zero_counterexample` in
  `Papers/arxiv_2109_14000/Invariance.lean`.
- **Formalized statement**: Both `Papers.arxiv_2109_14000.compartments_mem_Icc_one_and_sum_eq_one` and
  `Papers.arxiv_2109_14000.mem_admissibleSimplex_of_sirsvSolution` in
  `Papers/arxiv_2109_14000/Invariance.lean` formalize and prove the amended statement for all
  $t \ge t_0$.

## Source & Attribution

- **Title**: The Impact of Vaccine Hesitancy on Epidemic Spreading
- **Authors**: C. H. Leung, María E. Gibbs, and Philip E. Paré
- **Copyright**: Copyright © 2021 C. H. Leung, María E. Gibbs, and Philip E. Paré (retained under
  CC BY 4.0)
- **Source**: https://arxiv.org/abs/2109.14000 — formalized from `arXiv:2109.14000v1`
  (`main.tex`, submitted 2021-09-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as set
  forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2109_14000/`
  and the companion documentation `README.md` are an
  AI-generated formalization adapted from the source preprint by translating and formalizing its
  mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, assumptions, lemmas, propositions, and theorems in Sections II–III of
`arXiv:2109.14000v1` — together with analytical parameter-regime instantiations matching the
benchmark setups in Section IV — are formalized and proved unconditionally in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no
conditional hypotheses.

Numerical ODE simulation plots in Section IV and open research problems discussed in Section V
(networked extensions and the endemic-regime region of convergence when
$(1 - \kappa)\frac{\beta}{\gamma} > 1$) contain no formal theorems and are outside the scope of
the Lean proofs. One time-domain bound discrepancy in Lemma II.2 ($t \ge 0$ versus $t \ge t_0$) is
documented with a verified closed-form counterexample in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §II Model formulation, Definition II.1, Assumption 1 | `Papers/arxiv_2109_14000/Model.lean` | Vaccine hesitance $\kappa^{-1}$ (`Papers.arxiv_2109_14000.«sirs-v».vaccineHesitance`), effective ceiling $\underline{\kappa} := \min\{1, \kappa\}$ (`Papers.arxiv_2109_14000.«sirs-v».kappaBar`), grouped $\mathrm{SIRS}\text{-}V_\kappa$ vector field (`Papers.arxiv_2109_14000.«sirs-v».sirsvField`), compact convex admissible state simplex $\mathcal{S}$ (`Papers.arxiv_2109_14000.«sirs-v».admissibleSimplex`), and globally Lipschitz cutoff extension and global flow (`Papers.arxiv_2109_14000.«sirs-v».sirsvCutoffField`, `Papers.arxiv_2109_14000.«sirs-v».sirsvFlow`). |
| §II Population conservation & Lemmas II.1–II.2 | `Papers/arxiv_2109_14000/Invariance.lean` | Solution predicate (`Papers.arxiv_2109_14000.«sirs-v».IsSirsvSolutionOn`), unit population conservation (`Papers.arxiv_2109_14000.sum_eq_one_of_sirsvSolutionOn_Ici`), vaccinated ceiling $0 \le V(t) \le \underline{\kappa}$ (`Papers.arxiv_2109_14000.vaccinated_mem_Icc_kappaBar`, Lemma II.1), forward invariance of $[0, 1]^4$ and $\mathcal{S}$ for $t \ge t_0$ (`Papers.arxiv_2109_14000.compartments_mem_Icc_one_and_sum_eq_one`, `Papers.arxiv_2109_14000.mem_admissibleSimplex_of_sirsvSolution`, amended Lemma II.2), closed-form counterexample for $0 \le t < t_0$ (`Papers.arxiv_2109_14000.lemma_2_2_t_ge_zero_counterexample`), and flow invariance/uniqueness (`Papers.arxiv_2109_14000.sirsvFlow_mem_admissibleSimplex`, `Papers.arxiv_2109_14000.eq_sirsvFlow_of_sirsvSolution`). |
| §III Equilibria & reproduction numbers (Definitions III.1–III.3, Lemma III.1, Propositions 1–3, Lemma III.2) | `Papers/arxiv_2109_14000/Equilibria.lean` | Admissible equilibria, DFE, and EEP (`Papers.arxiv_2109_14000.«sirs-v».IsEquilibrium`, `Papers.arxiv_2109_14000.«sirs-v».IsDFE`, `Papers.arxiv_2109_14000.«sirs-v».IsEEP`), general $m \times m$ next-generation matrix spectral radius $\mathcal{R}_0 = \sigma(F G^{-1}) = \beta/\gamma$ and effective bound $\mathcal{R}_t \le (1 - V)\beta/\gamma$ (`Papers.arxiv_2109_14000.«sirs-v».infectedJacobian`, `Papers.arxiv_2109_14000.«sirs-v».nextGenerationMatrix`, `Papers.arxiv_2109_14000.«sirs-v».ngmBasicReproductionNumber`, `Papers.arxiv_2109_14000.«sirs-v».basicReproductionNumber`, `Papers.arxiv_2109_14000.basicReproductionNumber_eq_div`, `Papers.arxiv_2109_14000.«sirs-v».effectiveReproductionNumber`, `Papers.arxiv_2109_14000.effectiveReproductionNumber_le`), strict positivity of EEP (`Papers.arxiv_2109_14000.pos_of_isEEP`, `Papers.arxiv_2109_14000.vaccinated_eq_kappaBar_and_kappa_lt_one_of_isEEP`), DFE uniqueness (`Papers.arxiv_2109_14000.«sirs-v».dfeState`, `Papers.arxiv_2109_14000.existsUnique_isDFE`), EEP closed-form uniqueness and ratio $I^{(e)}/R^{(e)} = \omega/\gamma$ (`Papers.arxiv_2109_14000.«sirs-v».eepState`, `Papers.arxiv_2109_14000.isEEP_iff`, `Papers.arxiv_2109_14000.eepState_infected_div_recovered`), and threshold EEP existence criterion (`Papers.arxiv_2109_14000.exists_isEEP_iff_reproduction_gt_one`). |
| §III Global stability (Theorem 1) & §IV parameter regimes | `Papers/arxiv_2109_14000/Stability.lean` | Lyapunov stability, global attractivity, and global asymptotic stability on $\mathcal{S}$ (`Papers.arxiv_2109_14000.«sirs-v».IsLyapunovStableOn`, `Papers.arxiv_2109_14000.«sirs-v».IsGloballyAttractiveOn`, `Papers.arxiv_2109_14000.«sirs-v».IsGloballyAsymptoticallyStableOn`), DFE GAS necessary and sufficient condition $(1 - \kappa)\frac{\beta}{\gamma} \le 1$ (`Papers.arxiv_2109_14000.dfe_isGloballyAsymptoticallyStableOn_iff`, Theorem 1), arbitrary-$t_0$ trajectory convergence (`Papers.arxiv_2109_14000.tendsto_dfeState_of_sirsvSolution`), and Section IV parameter instantiations (`Papers.arxiv_2109_14000.section4_threshold_gas`, `Papers.arxiv_2109_14000.section4_superthreshold_gas`, `Papers.arxiv_2109_14000.section4_subthreshold_not_gas`). |
