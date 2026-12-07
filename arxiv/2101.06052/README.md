# Chance Constrained Sets Approximation: A Probabilistic Scaling Approach (`arXiv:2101.06052v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All mathematical results of `arXiv:2101.06052v2` (`Prob_scaling_Automatica.tex`) hold and are
proved in full under standard Lean axioms. Below we record five statement clarifications
encountered during formalization, each paired with compiling counterexamples on genuine carriers
in `Papers/arxiv_2101_06052/Errata.lean` and sharp theorem formulations in
`Papers/arxiv_2101_06052/ProbabilisticScaling.lean` and `Papers/arxiv_2101_06052/NormBasedSAS.lean`.

1. **Closedness and convexity of the ambient parameter domain $\Theta$ (`Prob_scaling_Automatica.tex`,
   Section 2 line 203; Definition 3, lines 659–667; Theorem 1, lines 674–689; Corollary 1,
   lines 740–745).**
   Section 2 introduces the design parameter domain as an arbitrary subset
   $\Theta \subseteq \mathbb{R}^{n_\theta}$ without explicit topological or convexity hypotheses,
   while Definition 3 defines $\gamma(w)$ via $\max_{\mathbb{S}(\gamma) \subseteq \mathbb{X}(w)} \gamma$
   and Theorem 2 (`lines 858–862`) allows $\gamma(w) = \infty$ when constraints have zero dual
   radius.
   - If $\Theta$ is not closed—for instance, $\Theta = (-1, 1) \subset \mathbb{R}$ with
     $\theta_c = 0 \in \Theta$, compact convex symmetric $\mathbb{S} = [-1/2, 1/2] \subset \Theta$,
     and deterministic $0 \cdot \theta \le 0$ (`counterexample_open_domain_scaling`)—the set of
     feasible scaling factors $[0, 2)$ has no greatest element, and its supremum $\bar{\gamma} = 2$
     yields $\mathbb{S}(\bar{\gamma}) = [-1, 1] \not\subseteq \mathbb{X}_\varepsilon$.
   - If $\Theta$ is closed and unbounded but non-convex—for instance, $\Theta = \mathbb{Z} \subset \mathbb{R}$
     with $\theta_c = 0 \in \Theta$, compact convex $\mathbb{S} = \{1\} \subset \Theta$, and
     $0 \cdot \theta \le 0$ (`counterexample_nonconvex_domain_infinite_scaling`)—every natural
     scaling factor $n \in \mathbb{N}$ satisfies $\theta_c \oplus n\mathbb{S} \subseteq \mathbb{X}(w)$,
     so $\gamma(w) = \infty$, whereas the extended-real scaled ray $[0, \infty)$ is not contained in
     $\Theta$.

   *Resolution*: For unconstrained $\Theta = \mathbb{R}^{n_\theta}$ (explicitly specified in
   Section 7, line 958), no domain hypotheses are needed (`probabilistic_scaling_univ`,
   `probabilistic_scaling_algorithm_univ`). For general subsets $\Theta \subseteq \mathbb{R}^{n_\theta}$,
   adding `IsClosed Θ` and `Convex ℝ Θ` (`probabilistic_scaling`,
   `probabilistic_scaling_algorithm`) ensures greatest-element attainment for finite scaling
   factors and ray containment at $\gamma = \infty$.

2. **Unconditional implication versus conditioning on $\{\bar{\gamma} > 0\}$ in Property 1
   (`Prob_scaling_Automatica.tex`, Appendix A.2, ``, lines 1134–1142).**
   Property 1 writes *"and suppose that $\bar{\gamma} = \gamma_{1+r:N} > 0$. Then, with probability
   no smaller than $1 - \delta$, it holds that
   $\mathsf{Pr}_{\mathbb{X}}\{\theta_c \oplus \bar{\gamma}\mathbb{S} \not\subseteq \mathbb{X}\} \le \varepsilon$."*
   Because $\bar{\gamma}$ is a function of the random sample, reading *"suppose that
   $\bar{\gamma} > 0$"* as conditioning on the event $\{\bar{\gamma} > 0\}$ does not hold in
   general: on $\Theta = \mathbb{R}$ with $\theta_c = 0$, $\mathbb{S} = [-1, 1]$, linear constraint
   $\theta \le w$ under $\mathsf{Pr}(w = 0) = 3/4$ and $\mathsf{Pr}(w = 1) = 1/4$ (so
   $\mathrm{Viol}(\theta_c) = 0$), and $N = 1, r = 0, \varepsilon = \delta = 1/2$
   (`counterexample_property1_conditional_probability`), the event $\{\bar{\gamma} > 0\}$ has
   probability $1/4 > 0$, yet whenever $\bar{\gamma} > 0$ one has $\bar{\gamma} = 1$ and
   $\mathsf{Pr}_w\{[-1, 1] \not\subseteq (-\infty, w]\} = 3/4 > \varepsilon$, giving conditional
   probability $0 < 1 - \delta$.

   *Resolution*: As used in the proof of Theorem 1 (`lines 691–695`), Property 1 holds as the
   unconditional sample-space implication bound
   $\mathsf{Pr}_{\mathbb{X}^N}\{\bar{\gamma} > 0 \Rightarrow \mathsf{Pr}_{\mathbb{X}}\{\theta_c \oplus \bar{\gamma}\mathbb{S} \not\subseteq \mathbb{X}\} \le \varepsilon\} \ge 1 - \delta$
   (`property_scale_sets_convex`, `property_scale_sets_starShaped`).

3. **Closedness and origin-star-shapedness in the nonconvex binary performance extension
   (`Prob_scaling_Automatica.tex`, Section 8, lines 1028–1050).**
   Section 8 notes that probabilistic scaling extends from linear inequalities to general
   (possibly nonconvex) binary performance specifications $\phi : \Theta \times \mathbb{W} \to \{0, 1\}$.
   When the scenario sets $\mathbb{X}(w) = \{\theta \in \Theta : \phi(\theta, w) = 0\}$ are
   nonconvex, containment of $\theta_c \oplus \gamma_2 \mathbb{S}$ in $\mathbb{X}(w)$ implies
   containment of $\theta_c \oplus \gamma_1 \mathbb{S}$ for $0 \le \gamma_1 \le \gamma_2$ only when
   $\mathbb{S}$ is star-shaped with respect to the origin ($0 \in \mathbb{S}$ and
   $\alpha \mathbb{S} \subseteq \mathbb{S}$ for $\alpha \in [0, 1]$; Definition 3 requires only
   $\mathbb{S} \subseteq \Theta$). Indeed, on $\Theta = \mathbb{R}$ with $\theta_c = 0$, compact
   convex $\mathbb{S} = [1, 2]$ ($0 \notin \mathbb{S}$), and closed two-point binary specification
   $\phi$ (`counterexample_binary_extension_non_starShaped`), $\mathrm{Viol}(\theta_c) = 0$ holds
   while $\mathbb{S}(\bar{\gamma}) \subseteq \mathbb{X}_\varepsilon$ fails for every sample path.

   *Resolution*: Assuming closedness of $\mathbb{X}(w)$ together with either origin-star-shapedness
   of $\mathbb{S}$ (`binary_probabilistic_scaling`, `continuous_sublevel_probabilistic_scaling`) or
   convexity of $\psi(\cdot, w)$ (`convex_sublevel_probabilistic_scaling`) yields the full
   $(1 - \delta)$-confidence guarantee.

4. **Implicit specialization $\Theta = \mathbb{R}^{n_\theta}$ in Section 6 norm-based scaling and
   candidate design (`Prob_scaling_Automatica.tex`, Section 2, lines 203, 229; Section 6,
   lines 850–866, 895–903; Appendix A.3, lines 1173–1176).**
   While Section 2 (`lines 203, 229`) defines $\mathbb{X}(w) = \{\theta \in \Theta : F(w)\theta \le g(w)\}$
   and Section 6.2 (`lines 875, 895`) uses $\mathbb{S}_{N_S}$ over a general constraint domain
   $\Theta \subseteq \mathbb{R}^{n_\theta}$, Theorem 2 (`lines 850–866`), its proof in
   Appendix A.3 (`lines 1173–1176`), and the dual-norm candidate optimization equivalence
   (`lines 895–903`) silently omit the membership constraint $\theta \in \Theta$. On a closed
   convex proper subset $\Theta = [-1, 1] \subset \mathbb{R}$ with $\theta_c = 0 \in
   \mathrm{int}\,\mathbb{X}(w)$, surjective $H = [2]$, and $F(w) = [1], g(w) = [4]$
   (`counterexample_norm_scaling_proper_domain`), `normScalingFactor` evaluates to $2$ whereas
   the true scaling factor `scalingFactor` is $1/2$, and all dual-norm candidate inequalities hold
   strictly ($0 + 2 \le 4$) even though $\theta_c \oplus H \mathbb{B}_2^1 = [-2, 2] \not\subseteq
   \mathbb{S}_{N_S}$.

   *Resolution*: `Papers/arxiv_2101_06052/NormBasedSAS.lean` proves both the exact general-domain
   formulas incorporating `setScalingFactor θc (normBasedShape H p) Θ` and `⊆ Θ`
   (`scalableSAS_normBasedShape_subset_iff`, `extScalableSAS_normBasedShape_subset_iff`,
   `scalingFactor_normBasedShape_eq`, `normCandidate_subset_sampledConstraintSet_iff`,
   `isRelaxedNormFeasible_zero_iff`) and the unconstrained $\Theta = \mathbb{R}^{n_\theta}$
   specializations (`scalingFactor_normBasedShape_univ_eq`, etc.).

5. **Full row rank (`Function.Surjective H.mulVec`) in the zero-scaling interior criterion
   (`Prob_scaling_Automatica.tex`, Section 6, lines 840 and 867–868).**
   Line `840` assumes only $s \ge n_\theta$ for $H \in \mathbb{R}^{n_\theta \times s}$ (noting
   square positive-definite $H$ only as a special case on line `841`), yet lines `867–868` state
   unconditionally that $\gamma(w) = 0$ if and only if $\theta_c \notin \mathrm{int}\,\mathbb{X}(w)$.
   Without full row rank of $H$, the reverse implication fails even on unconstrained
   $\Theta = \mathbb{R}^2$ with $s = n_\theta = 2$ and nonzero $H$: for $H = \mathrm{diag}(0, 1)$,
   $F(w) = I_2$, $g(w) = (0, 1)^\top$, and $\theta_c = (0, 0)^\top$
   (`counterexample_norm_zero_scaling_non_surjective`), $\theta_c \notin \mathrm{int}\,\mathbb{X}(w)$
   yet $\gamma(w) = \mathrm{normScalingFactor} = 1 \ne 0$.

   *Resolution*: The explicit full-row-rank hypothesis `Function.Surjective H.mulVec` is assumed in
   `normScalingFactor_eq_zero_iff_notMem_interior` and its closed-form and `_univ` variants in
   `Papers/arxiv_2101_06052/NormBasedSAS.lean`.

## Source & Attribution

- **Title**: *Chance constrained sets approximation: A probabilistic scaling approach -- EXTENDED VERSION*
- **Author(s)**: Martina Mammarella, Victor Mirasierra, Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene
- **Copyright**: Copyright © 2021 Martina Mammarella, Victor Mirasierra, Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06052 (`arXiv:2101.06052v2`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, properties, theorems, corollaries, analytical examples, and application
reductions of `arXiv:2101.06052v2` are formalized inside `namespace Papers.arxiv_2101_06052` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or conditional conjecture assumptions. Empirical Monte Carlo grid visualizations and
numerical solver plots in Figures 2–6 are outside theorem scope, while the exact mathematical
formulas, sample-size benchmarks, and probabilistic interval-prediction guarantees underlying all
examples are proved analytically.

## Module Map

### Paper Modules (`Papers/arxiv_2101_06052/`)

- `Papers/arxiv_2101_06052/Defs.lean`: Core formulation of uncertain linear inequalities
  $F(w)\theta \le g(w)$, scenario and robust feasible sets (`scenarioSet`, `robustSet`),
  probability of violation (`violationProb`, Definition 1), joint $\varepsilon$-chance-constrained
  sets and individual chance constraints (`chanceConstrainedSet`, `individualChanceSet`,
  Definition 2 and Remark 1), multi-sample constraint intersections (`sampledConstraintSet`),
  finite and extended-real scalable simple approximating sets (`scalableSAS`, `extScalableSAS`),
  maximal scaling factors with greatest-element attainment (`setScalingFactor`, `scalingFactor`,
  Definition 3), and norm-based shapes (`lpUnitBall`, `normBasedShape`).
- `Papers/arxiv_2101_06052/FormulationExamples.lean`: Strict separation between joint and
  individual chance constraints (`exists_individualChanceSet_not_subset_chanceConstrainedSet`),
  exact closed-form evaluation of the planar tangent-halfspace circle example
  $\mathbb{X}_\varepsilon = \frac{1}{\cos(\pi \varepsilon)}\mathbb{B}_2^2$ under
  `TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)` and its strict expansion over the unit
  robust disk (`circleTangent_robustSet_eq_unitBall`, `circleTangent_chanceConstrainedSet_eq`,
  Example 1 / Figure 1), an explicit discrete three-point Dirac witness establishing nonconvexity
  for the three-dimensional uncertain linear inequality family
  (`exists_nonconvex_illustrative_chanceConstrainedSet`, Example 2, whose Figure 2 plots an
  empirical Monte Carlo grid under $\mathcal{N}(0, \Sigma) \times \mathrm{Unif}([0, 1]^3)$),
  chance-constrained optimization inner-approximation bounds (`cco_sInf_le_of_inner_approx`), and
  exact reductions of Stochastic Model Predictive Control (`smpcChanceSet_eq_chanceConstrainedSet`)
  and probabilistic set-membership estimation (`probabilisticFPS_eq_chanceConstrainedSet`).
- `Papers/arxiv_2101_06052/LearningBound.lean`: Polynomial $(\alpha, k)$-Boolean functions
  (`IsAlphaKBooleanFunction` over `BooleanCircuit.Formula`, Definition 4 in Appendix A.1),
  $(1, n_\ell)$-Boolean representation of the joint linear violation indicator
  (`isAlphaKBooleanFunction_linearViolationIndicator`), the uniform statistical learning-theory
  inner-approximation bound $N \ge N_{\mathrm{LT}}$ (`learningTheoryBound`,
  `learning_theory_bound`, Lemma 1), Stochastic Model Predictive Control specialization
  (`smpc_learning_theory_bound`, Remark 2), and certified numerical bounds
  $114526 < N_{\mathrm{LT}}(25, 14, 0.05, 10^{-6}) \le 114527$ and
  $13010 < N_{\mathrm{LT}}(3, 4, 0.05, 10^{-6}) \le 13011$ (`learningTheoryBound_smpc_benchmark`,
  `learningTheoryBound_example3_benchmark`).
- `Papers/arxiv_2101_06052/ProbabilisticScaling.lean`: Order-statistic discarding count bounds
  (`card_lt_orderStatistic_le`), Borel measurability of $w \mapsto \gamma(w)$ without topological
  restrictions on the shape set (`measurable_scalingFactor`), the random-set order-statistic
  scaling property (`property_scale_sets_convex`, `property_scale_sets_starShaped`, Property 1 in
  Appendix A.2), the probabilistic scaling guarantee (`probabilistic_scaling`,
  `probabilistic_scaling_univ`, Theorem 1), the explicit linear-in-$1/\varepsilon$ rule
  $N_\gamma \ge \frac{7.47}{\varepsilon}\ln\frac{1}{\delta}$ with
  $r = \lfloor \varepsilon N_\gamma / 2 \rfloor$ (`binomialCdf_le_of_algorithm_rule`,
  `probabilistic_scaling_algorithm`, `probabilistic_scaling_algorithm_univ`, Algorithm 1 and
  Corollary 1) together with the $(N_\gamma, r) = (2065, 51)$ and $N_\gamma = 2120$ benchmarks
  (`algorithmSampleBound_benchmarks`), sampled-polytope shapes and Chebyshev inscribed balls
  (`sampledPolytope_probabilistic_scaling`, `chebyshevBall_subset_sampledConstraintSet_iff`,
  Section 5), and extensions to binary performance functions and nonlinear sublevel constraints
  (`binary_probabilistic_scaling`, `convex_sublevel_probabilistic_scaling`, Section 8).
- `Papers/arxiv_2101_06052/NormBasedSAS.lean`: General-domain and unconstrained ($\Theta =
  \mathbb{R}^{n_\theta}$) closed-form $\ell_p$--$\ell_{p^*}$ dual-norm scaling factors
  (`scalingFactor_normBasedShape_eq`, `scalingFactor_normBasedShape_univ_eq`, Theorem 2 and
  Appendix A.3) with explicit $(2, 2)$, $(1, \infty)$, and $(\infty, 1)$ specializations,
  zero-scaling characterization via $\theta_c \notin \mathrm{int}\,\mathbb{X}(w)$ under full row
  rank (`normScalingFactor_eq_zero_iff_notMem_interior`), convex candidate and soft-constrained
  relaxed norm-based design formulations (`normCandidate_subset_sampledConstraintSet_iff`,
  `isRelaxedNormFeasible_zero_iff_of_subset`, `exists_relaxedNormFeasible`,
  `convex_relaxedNormFeasibleSet`, Section 6.2), and Gaussian radial basis function network
  diagonal $\ell_\infty$ box identity and tight extreme-parameter interval prediction bounds
  (`scalableSAS_diagonal_normBasedShape_top_eq_Icc`, `rbfn_member_interval_bounds`,
  `rbfn_extreme_tight_interval_bounds`, `rbfn_diagonal_probabilistic_scaling_guarantee`,
  Section 7).
- `Papers/arxiv_2101_06052/Errata.lean`: Compiling genuine-carrier counterexamples documenting all
  statement clarifications recorded in `## Formalization Notes`.

### Shared Foundation Modules (`PaperLib/`)

- `PaperLib/Optimization/ChanceConstrained/LpDualAttainment.lean`: Attainment of the
  $\ell_{p^*}$ dual norm over closed $\ell_p$ unit balls across all Hölder conjugate exponent pairs
  $p, q \in [1, \infty]$.
- `PaperLib/Optimization/ChanceConstrained/OrderStatisticDiscard.lean`: Binomial cumulative
  distribution function, Alamo's logarithmic-radical lower-tail Chernoff--Bennett bound, and
  extended-real order-statistic tail bounds for $[0, \infty]$-valued i.i.d. random variables.
- `PaperLib/Probability/EmpiricalProcess/HalfspaceShattering.lean`: Radon-partition
  Vapnik--Chervonenkis dimension bound $\mathrm{VCdim}(\mathcal{H}_d^+) \le d$ for open homogeneous
  linear halfspaces and one-sided double-sample coordinate-swap symmetrization.
