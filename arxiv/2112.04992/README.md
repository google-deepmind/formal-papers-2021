# A Markov Process for an Infinite Age-Structured Population (`arXiv:2112.04992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominika Jasińska and Yuri Kozitsky, *A Markov process for an infinite
age-structured population* (`arXiv:2112.04992v1`). All definitions, intermediate propositions and
lemmas, Kolmogorov Cauchy-problem semigroup theory, Fokker–Planck uniqueness, martingale-problem
well-posedness, pathwise Poisson-immigration realization, stationary Poisson measure $\pi_\varrho$,
and temporal ergodicity (Theorem 4.3) are verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *A Markov process for an infinite age-structured population*
- **Author(s)**: Dominika Jasińska, Yuri Kozitsky
- **Copyright**: Copyright © 2021 Dominika Jasińska, Yuri Kozitsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04992 (`arXiv:2112.04992v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

The entire formalization compiles under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and proves all compiled definitions and results from `main.tex`
(Sections 1–5 and Appendix). Six statement discrepancies in intermediate results of
`arXiv:2112.04992v1`—most notably working in bounded Borel maps
`BoundedBorelMap (MarkedConfig V σ) ℝ` rather than $C_{\mathrm{b}}(\widehat{\Gamma})$ where the
one-point compactified age topology causes $L F^\theta$, $\theta_t$, $F^{\theta_s}$, and $F_t^\theta$
to be discontinuous—are documented with Lean-verified counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Module Map

- **Reusable library prerequisite (`PaperLib`)**:
  - [`PaperLib/Probability/MarkovProcess/ConvergenceDetermining.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovProcess/ConvergenceDetermining.lean):
    Ethier–Kurtz Theorem 3.4.5(a)–(b) relating separating, strongly separating, and
    convergence-determining families of bounded continuous functions on metric spaces.
- **Umbrella export**: [`Papers/arxiv_2112_04992.lean`](Papers/arxiv_2112_04992/).
- **Section 2 (Configuration spaces, metrics, observables, and Kolmogorov operator)**:
  - [`CompactAge.lean`](Papers/arxiv_2112_04992/CompactAge.lean): One-point compactified age metric $(\mathbb{R}_+, r)$
    and continuity characterization (Propositions 2.1–2.2, Appendix triangle inequality).
  - [`AgeTestFunctions.lean`](Papers/arxiv_2112_04992/AgeTestFunctions.lean): Age test functions $u_n, w_{k,n}$,
    differentiability (`IsContAgeDiff`, Definition 2.3), and canonical exponent sequence.
  - [`MarkSpace.lean`](Papers/arxiv_2112_04992/MarkSpace.lean): Finite-age mark space $(\mathcal{A}, \rho)$ (Propositions
    2.4–2.5).
  - [`MultiConfig.lean`](Papers/arxiv_2112_04992/MultiConfig.lean): Simple and multiple spatial configurations $\Gamma$,
    $\breve{\Gamma}$, canonical countable test family $\mathcal{V}$, Polish metric structure.
  - [`MarkedConfig.lean`](Papers/arxiv_2112_04992/MarkedConfig.lean): Marked configuration space $(\widehat{\Gamma}, \kappa)$,
    Proposition 2.6, repaired ground projection Lipschitz bound (`2 * dist`, Eq. (2.17)), and
    Polish completeness/separability (Proposition 2.7).
  - [`PotentialCharacteristics.lean`](Papers/arxiv_2112_04992/PotentialCharacteristics.lean): Departure rate hypotheses
    (`IsDepartureRate`, Assumption 1.1), single-particle potentials $\Theta$, cumulative hazard $M$,
    evolved potentials $\theta_t, g_t$, and characteristic PDE/bounds (Eqs. (3.1)–(3.14)).
  - [`ConfigObservables.lean`](Papers/arxiv_2112_04992/ConfigObservables.lean): Exponential observables $F^\theta$,
    configuration convolution, Poisson measure $\pi_\varrho$, and Propositions 2.8 and 2.9(i), (iii), (iv).
  - [`ConfigBpClosure.lean`](Papers/arxiv_2112_04992/ConfigBpClosure.lean): Bounded pointwise closure ($bp$-closure)
    characterization and Proposition 2.9(ii).
  - [`KolmogorovOperator.lean`](Papers/arxiv_2112_04992/KolmogorovOperator.lean): Kolmogorov operator $L = L_1 + L_2 + L_3$,
    explicit actions (Eqs. (2.29)–(2.37)), repaired Proposition 2.10 (`BoundedBorelMap`),
    sharp `CompactAge` continuity, and counterexample on $\mathbb{R}$.
- **Section 3 (Kolmogorov Cauchy problem, semigroup, resolvent, and Hille–Yosida)**:
  - [`KolmogorovEvolution.lean`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean),
    [`KolmogorovEvolutionAction.lean`](Papers/arxiv_2112_04992/KolmogorovEvolutionAction.lean),
    [`KolmogorovEvolutionRegularity.lean`](Papers/arxiv_2112_04992/KolmogorovEvolutionRegularity.lean): Evolved observables
    $F_t^\theta, F_t^{\theta_s}$, discontinuity counterexamples on $\mathbb{R}$, pointwise ODE
    $\partial_t F_t^\theta = L F_t^\theta$, and Propositions 3.1–3.2.
  - [`KolmogorovSemigroup.lean`](Papers/arxiv_2112_04992/KolmogorovSemigroup.lean): Countable rational span, counterexamples
    to Remark 3.3 and continuity of $\mathcal{C}_0$, separable Banach space
    $\mathcal{C}$, and Markov contraction semigroup $S_{\mathrm{obs}}(t)$ ($\|S_{\mathrm{obs}}(t)\| = 1$).
  - [`KolmogorovResolvent.lean`](Papers/arxiv_2112_04992/KolmogorovResolvent.lean): Laplace resolvent $F_{\lambda, \theta_s}$,
    repaired upper bound (Eq. (3.39)), Lemma 3.4, and Lemma 3.5.
  - [`KolmogorovHilleYosida.lean`](Papers/arxiv_2112_04992/KolmogorovHilleYosida.lean): Pre-domain $\mathcal{D}_0(L)$, closed
    domain $\mathcal{D}(L)$ (Definition 3.6, Lemma 3.7), Hille–Yosida Theorem 3.8 (with repaired
    Eq. (3.44) and counterexample), and Definitions 4.1–4.2 (`IsAgeStructuredMartingaleSolution`,
    `IsStationaryMarkedDist`).
- **Section 4–5 (Transition kernels, pathwise Markov realization, uniqueness, and ergodicity)**:
  - [`SurvivalShiftKernel.lean`](Papers/arxiv_2112_04992/SurvivalShiftKernel.lean): Survival-shift kernel $\delta_{\hat{\gamma}}^t$
    and Laplace product identity.
  - [`TransitionKernel.lean`](Papers/arxiv_2112_04992/TransitionKernel.lean): Shifted measures $\mu^t$, immigrant Poisson
    measures $\pi_t$, evolved measures $\mu_t$, transition kernel $p_t^{\hat{\gamma}}$,
    Chapman–Kolmogorov identity, and projective finite-dimensional marginals.
  - [`PoissonImmigrants.lean`](Papers/arxiv_2112_04992/PoissonImmigrants.lean) &
    [`MarkovRealizationLaplace.lean`](Papers/arxiv_2112_04992/MarkovRealizationLaplace.lean): Explicit Poisson-immigration
    and exponential-clock path space $\Omega$ and Laplace functional computation.
  - [`MarkovRealization.lean`](Papers/arxiv_2112_04992/MarkovRealization.lean): Right-continuous, progressively measurable
    Markov process $\mathcal{X}(t)$ solving the martingale problem for $(L, \mathcal{D}(L), \mu_0)$
    with exact finite-dimensional laws.
  - [`FokkerPlanck.lean`](Papers/arxiv_2112_04992/FokkerPlanck.lean) &
    [`FokkerPlanckUniqueness.lean`](Papers/arxiv_2112_04992/FokkerPlanckUniqueness.lean): Fokker–Planck equation (Definition
    5.1), Lemma 5.2 existence and uniqueness via Lerch's Laplace uniqueness theorem.
  - [`MartingaleUniqueness.lean`](Papers/arxiv_2112_04992/MartingaleUniqueness.lean): Ethier–Kurtz conditioning argument
    (Ethier–Kurtz Proposition 4.2) and uniqueness of all finite-dimensional marginals.
  - [`StationaryErgodicity.lean`](Papers/arxiv_2112_04992/StationaryErgodicity.lean): Stationary Poisson measure $\pi_\varrho$,
    temporal ergodicity $\mu_t \Rightarrow \pi_\varrho$, and
    uniqueness of the stationary distribution.
  - [`MainTheorem.lean`](Papers/arxiv_2112_04992/MainTheorem.lean): Unified Theorem 4.3 and concrete
    non-degenerate intended-domain witness on $(X = \mathbb{R}, \chi = \mathrm{volume},
    m = \mathrm{exampleDepartureRate})$.

## Formalization Notes

All notes below concern compiled claims in Dominika Jasińska and Yuri Kozitsky,
*A Markov process for an infinite age-structured population*, `arXiv:2112.04992v1`
(`main.tex`) that fail verbatim under the paper's stated
standing hypotheses (Assumption 1.1 and locally finite positive Radon measure $\chi$). Each item
records the compiled source location, a Lean-verified counterexample on canonical carriers
satisfying all standing hypotheses, and the sharp repaired statement formalized in Lean 4.

### 1. Ground projection Lipschitz constant (Eq. (2.17), Section 2.2)

- **Source statement**: Section 2.2 asserts
  $$d(\breve{p}(\hat{\gamma}), \breve{p}(\hat{\gamma}')) \le \kappa(\hat{\gamma}, \hat{\gamma}')$$
  with unit constant on the ground projection $\breve{p} : \widehat{\Gamma} \to \breve{\Gamma}$.
- **Discrepancy**: Comparing $\hat{\gamma} = \{(x_0, 1)\}$ and $\hat{\gamma}' = \varnothing$, both
  $d$ and $\kappa$ weight each spatial test function $v_s$ by $2^{-s}$, while $\kappa$ additionally
  weights age test functions $w_{k,n}$ by $2^{-(k+n)}$. Since $w_{1,n} \equiv 1$ contributes total
  weight $\sum_{n \ge 1} 2^{-(1+n)} = \frac{1}{2}$ while $w_{k,n} < 1$ for $k \ge 2$, one can have
  $d(\breve{p}(\hat{\gamma}), \breve{p}(\hat{\gamma}')) > \kappa(\hat{\gamma}, \hat{\gamma}')$.
- **Counterexample**: [`exists_not_multiConfigDist_toMultiConfig_le_markedConfigDist_real`](Papers/arxiv_2112_04992/MarkedConfig.lean) on $X = \mathbb{R}$ with $x_0 = 0$.
- **Repair**: [`multiConfigDist_toMultiConfig_le`](Papers/arxiv_2112_04992/MarkedConfig.lean) establishes the sharp Lipschitz
  bound $d(\breve{p}(\hat{\gamma}), \breve{p}(\hat{\gamma}')) \le 2\,\kappa(\hat{\gamma}, \hat{\gamma}')$,
  which suffices identically for Proposition 2.7.

### 2. Continuity of $L F^\theta$ (Proposition 2.10, Section 2.3)

- **Source statement**: Under Assumption 1.1 alone, Proposition 2.10 states that the
  Kolmogorov operator satisfies $L : \mathcal{F}_\Theta \to C_{\mathrm{b}}(\widehat{\Gamma})$.
- **Discrepancy**: Assumption 1.1 only assumes continuity of $m$ on
  $X \times \mathbb{R}_+$ with the Euclidean age topology, whereas $\widehat{X} = X \times (\mathbb{R}_+, r)$
  carries the one-point compactified age topology in which $\alpha \to +\infty$ converges to $0$.
  For $X = \mathbb{R}$, $\chi = \mathrm{volume}$, and $m(x, \alpha) = \alpha / (1 + \alpha)$
  (which satisfies Assumption 1.1), $(L_2 F^\theta)(\{(0, \alpha)\})$ fails to converge
  to $(L_2 F^\theta)(\{(0, 0)\})$ as $\alpha \to +\infty$, so $L F^\theta$ is bounded Borel but
  discontinuous on $\widehat{\Gamma}$.
- **Counterexample**: [`not_continuous_kolmogorovOp_configObs_real`](Papers/arxiv_2112_04992/KolmogorovOperator.lean).
- **Repair**: [`kolmogorovOpConfigObsBorel`](Papers/arxiv_2112_04992/KolmogorovOperator.lean) packages $L F^\theta$ in
  `BoundedBorelMap (MarkedConfig V σ) ℝ`, and [`continuous_kolmogorovOp_configObs_of_compactAge`](Papers/arxiv_2112_04992/KolmogorovOperator.lean)
  proves continuity under the sharp additional hypothesis that $m$ descends continuously to
  $X \times (\mathbb{R}_+, r)$.

### 3. Continuity of evolved test potentials and observables (Eqs. (3.1) and (3.6), Section 3.1)

- **Source statement**: Section 3.1 asserts that $\theta_t$ is continuous on
  $\widehat{X} = X \times (\mathbb{R}_+, r)$ and that $F^{\theta_s}, F_t^\theta \in C_{\mathrm{b}}(\widehat{\Gamma})$
  for all $t \ge 0$ and $\theta \in \Theta$ under Assumption 1.1.
- **Discrepancy**: Even for constant departure rate $m \equiv 1$ on $X = \mathbb{R}$, shifting age
  gives $\theta_1(x, \alpha) = e^{-1}\theta(x, \alpha + 1) \to e^{-1}\theta(x, 0)$ as
  $\alpha \to +\infty$ under the compactified metric $r$ (since $w_{k,n}(\alpha + 1) \to 1$),
  whereas $\theta_1(x, 0) = e^{-1}\theta(x, 1) \neq e^{-1}\theta(x, 0)$ whenever $k \ge 2$ and
  $v_s(x) > 0$. Consequently neither $\theta_1$ nor $F^{\theta_1}, F_1^\theta$ is continuous on
  $\widehat{X}$ or $\widehat{\Gamma}$.
- **Counterexamples**: [`not_continuous_evolvedTheta_compactAge_real`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean),
  [`not_continuous_shiftedEvolvedObs_real`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean), and
  [`not_continuous_evolvedObs_real`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean).
- **Repair**: Formulate [`evolvedObs`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean) and
  [`shiftedEvolvedObs`](Papers/arxiv_2112_04992/KolmogorovEvolution.lean) inside `BoundedBorelMap (MarkedConfig V σ) ℝ`
  (preserving all $bp$-density, Borel-generation, pointwise ODE, and Hille–Yosida arguments).

### 4. Cardinality and continuity of $\mathcal{C}_0$ (Remark 3.3 and Eq. (3.36), Section 3.3)

- **Source statement**: Remark 3.3 states that $\mathcal{C}_0 = \mathrm{span}_{\mathbb{R}}\{F^{\theta_s} : s \in \mathbb{Q}_+, \theta \in \Theta\}$
  is countable and lies in $C_{\mathrm{b}}(\widehat{\Gamma})$.
- **Discrepancy**: As an $\mathbb{R}$-linear span containing nonzero elements $F^{\theta_1}$,
  $\mathcal{C}_0$ has continuum cardinality via $c \mapsto c F^{\theta_1}$; moreover, by item 3,
  $\mathcal{C}_0 \not\subseteq C_{\mathrm{b}}(\widehat{\Gamma})$ even for $m \equiv 1$ on $\mathbb{R}$.
- **Counterexamples**: [`not_countable_kolmogorovObsSpan₀`](Papers/arxiv_2112_04992/KolmogorovSemigroup.lean) and
  [`not_subset_continuous_kolmogorovObsSpan₀_real`](Papers/arxiv_2112_04992/KolmogorovSemigroup.lean).
- **Repair**: Formalize $\mathcal{C}_0$ (`kolmogorovObsSpan₀`) and its closure $\mathcal{C}$
  (`kolmogorovBanachSpace`) inside `BoundedBorelMap (MarkedConfig V σ) ℝ`; the generating family
  [`countable_kolmogorovObsGen`](Papers/arxiv_2112_04992/KolmogorovSemigroup.lean) and the $\mathbb{Q}$-linear span
  [`countable_kolmogorovObsSpanRat`](Papers/arxiv_2112_04992/KolmogorovSemigroup.lean) are countable, which yields
  separability of the Banach space $\mathcal{C}$.

### 5. Strict resolvent upper bound (Eq. (3.39), Section 3.3)

- **Source statement**: Eq. (3.39) states $0 < F_{\lambda, \theta_s}(\hat{\gamma}) < 1/\lambda$
  for every $\hat{\gamma} \in \widehat{\Gamma}$ and $\lambda > 0$.
- **Discrepancy**: Under the standing locally-finite assumption on $\chi$, when $\chi = 0$ (or
  $\chi$ assigns zero mass to the spatial support of $\theta$), $F_t^{\theta_s}(\varnothing) = 1$
  for all $t \ge 0$, so $F_{\lambda, \theta_s}(\varnothing) = \int_0^\infty e^{-\lambda t}\, dt = 1/\lambda$.
- **Counterexample**: [`resolventEvolvedObs_empty_zero_measure_eq_inv`](Papers/arxiv_2112_04992/KolmogorovResolvent.lean).
- **Repair**: [`resolventEvolvedObs_le_inv`](Papers/arxiv_2112_04992/KolmogorovResolvent.lean) establishes the unconditional
  non-strict bound $F_{\lambda, \theta_s}(\hat{\gamma}) \le 1/\lambda$ (which already yields
  $\|R_\lambda(L)\| \le 1/\lambda$ in Lemma 3.7), and [`resolventEvolvedObs_lt_inv_of_lt_one`](Papers/arxiv_2112_04992/KolmogorovResolvent.lean)
  establishes strict inequality whenever $F^{\theta_s}(\hat{\gamma}) < 1$.

### 6. Missing survival factor in Theorem 3.8 explicit solution (Eq. (3.44), Section 3.3)

- **Source statement**: Theorem 3.8 writes the classical solution starting from $F^{\theta_s}$ as
  $$F_t(\hat{\gamma}) = \exp\left[\int_0^t \left(\int_X \theta_s(x, \alpha)\, \chi(dx)\right) d\alpha\right] F^{\theta_{t+s}}(\hat{\gamma}),$$
  omitting the factor $e^{-M(x, \alpha)}$ inside the integral (compare Eq. (3.6) and Eq. (3.37)).
- **Discrepancy**: Even on $X = \mathbb{R}$ with $\chi = \mathrm{volume}$, $m \equiv 1$, $s = 0$,
  $t = 1$, and $\hat{\gamma} = \varnothing$, omitting $e^{-M(x, \alpha)} = e^{-\alpha}$ produces a
  strictly smaller numerical value than the true classical solution $F_1^{\theta_0}(\varnothing)$.
- **Counterexample**: [`not_eq_naive_i7_real`](Papers/arxiv_2112_04992/KolmogorovHilleYosida.lean).
- **Repair**: [`isClassicalSolution_shiftedEvolvedObs`](Papers/arxiv_2112_04992/KolmogorovHilleYosida.lean) verifies the
  corrected formula with integrand $\theta_s(x, \alpha) e^{-M(x, \alpha)}$.
