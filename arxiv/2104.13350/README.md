# Queues with Updating Information: Finding the Amplitude of Oscillations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the functional differential equation (FDE) model, Hopf-bifurcation
fixed-point equations, Taylor amplitude approximations, upper-bound inequality, and multi-queue
cluster reductions from `arXiv:2104.13350v1`.

## Formalization Notes

The notes below record three typographical/algebraic discrepancies encountered when formalizing the
compiled LaTeX source `deterministic_update_system.tex` of Philip
Doldo and Jamol Pender, *Queues with Updating Information: Finding the Amplitude of Oscillations*,
`arXiv:2104.13350v1` (2021-04-27), together with their formal counterexamples in
`Papers/arxiv_2104_13350/Benchmarks.lean` and the corresponding repaired Lean declarations.

---

### 1. Critical-Delay Parameter Condition in Section 2

- **Compiled source location (`arXiv:2104.13350v1`)**:
  `deterministic_update_system.tex`, Section 2
  (``), line 176.
- **Printed statement**:
  Summarizing the linear stability threshold from Novitzky and Pender (*To update or not update:
  Queues with information updates*), line 176 writes that the FDE system undergoes a Hopf
  bifurcation at
  $$
  \Delta_{\mathrm{cr}} = \frac{\ln\!\left(1 + \frac{2}{\frac{\lambda\theta}{\mu N} - 1}\right)}{\mu}
  $$
  "provided that $\frac{\lambda}{\mu N} < 1$."
- **Note**:
  The dimensionless sensitivity parameter appearing inside the denominator of $\Delta_{\mathrm{cr}}$
  is $\frac{\lambda\theta}{\mu N}$, rather than $\frac{\lambda}{\mu N}$, and the inequality must
  point in the supercritical direction $\frac{\lambda\theta}{\mu N} > 1$. When
  $0 < \frac{\lambda\theta}{\mu N} < 1$ (which holds, in particular, whenever $\theta = 1$ and
  $\frac{\lambda}{\mu N} < 1$), the denominator $\frac{\lambda\theta}{\mu N} - 1$ lies in $(-1, 0)$
  and the logarithm argument
  $1 + \frac{2}{\frac{\lambda\theta}{\mu N} - 1} = \frac{\frac{\lambda\theta}{\mu N} + 1}{\frac{\lambda\theta}{\mu N} - 1} < -1 < 0$
  is strictly negative (while at $\frac{\lambda\theta}{\mu N} = 1$ the denominator vanishes);
  moreover, for all $\frac{\lambda\theta}{\mu N} \le 1$ and $\Delta > 0$ the linear transversal
  multiplier $J_{\perp} = e^{-\mu\Delta} - \frac{\lambda\theta}{\mu N}(1 - e^{-\mu\Delta})$
  satisfies $|J_{\perp}| < 1$, so the symmetric equilibrium is globally asymptotically stable and no
  oscillation bifurcation occurs.
- **Formal counterexample**:
  `Papers.arxiv_2104_13350.erratum_criticalDelay_condition_counterexample` in
  `Papers/arxiv_2104_13350/Benchmarks.lean` instantiates the two-queue FDE model at
  $(\lambda, \mu, \theta, N) = (1, 1, 1, 2)$ (satisfying all standing positivity assumptions and
  the printed condition $\frac{\lambda}{\mu N} = \frac{1}{2} < 1$) and proves that:
  1. the logarithm argument $1 + \frac{2}{\frac{\lambda\theta}{\mu N} - 1}$ equals $-3 < 0$,
  2. $|J_{\perp}| = |\mathrm{transversalMultiplier}(1, 1, 1, \Delta, 2)| < 1$ for every $\Delta > 0$,
     and
  3. every FDE trajectory `IsUpdatingQueueSol 2 1 1 1 Δ q` converges globally to the symmetric
     equilibrium $(1/2, 1/2)$ as $t \to \infty$.
- **Amended declarations**:
  `Papers.arxiv_2104_13350.criticalDelay_pos`,
  `Papers.arxiv_2104_13350.transversalMultiplier_lt_neg_one_iff`,
  `Papers.arxiv_2104_13350.existsUnique_twoQueueFixedPt_Iio_half_rho`,
  `Papers.arxiv_2104_13350.twoQueuePeriodicSol_spec`, and
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.tendsto_equilibrium_of_subcritical`
  (`Papers/arxiv_2104_13350/Defs.lean`, `Papers/arxiv_2104_13350/TwoQueueFixedPoint.lean`, and
  `Papers/arxiv_2104_13350/TwoQueueDynamics.lean`) state the exact threshold
  $1 < \frac{\lambda\theta}{\mu N}$.

---

### 2. Derivative Order Inside the Quadratic Discriminant of Theorem 2.4

- **Compiled source location (`arXiv:2104.13350v1`)**:
  `deterministic_update_system.tex`, Section 2.1, Theorem 2.4
  (``), line 400 (theorem statement) and line 428 (proof).
- **Printed statement**:
  Substituting the second-order Taylor polynomial
  $f(L) \approx f(0) + f'(0)L + \frac{1}{2}f''(0)L^2$ into the two-queue fixed-point equation
  $\rho - L = L e^{-\mu\Delta} + \rho f(L)(1 - e^{-\mu\Delta})$, both displays print
  $$
  L^* = -\frac{1 + e^{-\mu\Delta} + \rho f'(0)(1 - e^{-\mu\Delta})}{\rho f''(0)(1 - e^{-\mu\Delta})}
  \pm \frac{\sqrt{\bigl(1 + e^{-\mu\Delta} + \rho f'(0)(1 - e^{-\mu\Delta})\bigr)^2
    - 2\rho^2 f'(0)(1 - e^{-\mu\Delta})\bigl(f(0)(1 - e^{-\mu\Delta}) - 1\bigr)}}{\rho f''(0)(1 - e^{-\mu\Delta})},
  $$
  with first derivative $f'(0)$ instead of second derivative $f''(0)$ in the $-2\rho^2(\cdots)$
  term under the radical.
- **Note**:
  Rearranging $\rho - L = L e^{-\mu\Delta} + \rho\bigl(f(0) + f'(0)L + \frac{1}{2}f''(0)L^2\bigr)(1 - e^{-\mu\Delta})$
  yields the quadratic equation $A_2 L^2 + B L + C = 0$ with
  $A_2 = \frac{1}{2}\rho f''(0)(1 - e^{-\mu\Delta})$,
  $B = 1 + e^{-\mu\Delta} + \rho f'(0)(1 - e^{-\mu\Delta})$, and
  $C = \rho\bigl(f(0)(1 - e^{-\mu\Delta}) - 1\bigr)$. By the quadratic formula, the discriminant
  $B^2 - 4 A_2 C$ has second-derivative factor
  $-4 A_2 C = -2\rho^2 f''(0)(1 - e^{-\mu\Delta})\bigl(f(0)(1 - e^{-\mu\Delta}) - 1\bigr)$
  (matching the denominator $2 A_2 = \rho f''(0)(1 - e^{-\mu\Delta})$ and the Quadratic numerical
  column in Table 1, ``, lines 544–580).
- **Formal counterexample**:
  `Papers.arxiv_2104_13350.erratum_quadraticApproxLPaper_counterexample` in
  `Papers/arxiv_2104_13350/Benchmarks.lean` evaluates the printed formula `quadraticApproxLPaper` at
  the paper's supercritical benchmark parameters $(\lambda, \mu, \theta, \Delta) = (10, 1, 1, 1)$
  (where $\frac{\lambda\theta}{2\mu} = 5 > 1$, $\Delta_{\mathrm{cr}} = \ln(3/2) < 1$, and both the
  printed discriminant and the corrected discriminant are strictly positive) and proves that for
  both sign choices $\mathrm{sgn} \in \{1, -1\}$, `quadraticApproxLPaper 10 1 1 1 sgn` does not
  satisfy the second-order Taylor equation.
- **Amended declarations**:
  `Papers.arxiv_2104_13350.quadraticApproxL`,
  `Papers.arxiv_2104_13350.quadraticApproxAmplitude`,
  `Papers.arxiv_2104_13350.quadraticApproxL_solves`, and
  `Papers.arxiv_2104_13350.quadraticApproxL_iff_solves` in
  `Papers/arxiv_2104_13350/TwoQueueApproximations.lean` (verified on the benchmark parameters in
  `Papers.arxiv_2104_13350.twoQueue_supercritical_benchmark`).

---

### 3. Numerator Factor in the Auxiliary $g'(0)$ Display Inside Theorem 3.1

- **Compiled source location (`arXiv:2104.13350v1`)**:
  `deterministic_update_system.tex`, Section 3.2, inside the proof of
  Theorem 3.1, line 1084.
- **Printed statement**:
  For the odd-$N$ reduced logit function
  $$
  g(x) = \frac{e^{-\theta x}}{\frac{N+1}{2} e^{-\theta x} + \frac{N-1}{2} e^{-\frac{2\rho\theta}{N-1}} e^{\theta\frac{N+1}{N-1}x}}
  = \frac{2}{(N+1) + (N-1)e^{-\frac{2\rho\theta}{N-1}} e^{\frac{2N\theta}{N-1}x}},
  $$
  the auxiliary display at line 1084 writes
  $$
  g'(0) = \frac{-2\theta(N+1) e^{-\frac{2\rho\theta}{N-1}}}{\bigl((N+1) + (N-1)e^{-\frac{2\rho\theta}{N-1}}\bigr)^2}.
  $$
- **Note**:
  Differentiating the denominator $(N+1) + (N-1)e^{-\frac{2\rho\theta}{N-1}} e^{\frac{2N\theta}{N-1}x}$
  with respect to $x$ at $x = 0$ yields $(N-1)\cdot \frac{2N\theta}{N-1} e^{-\frac{2\rho\theta}{N-1}} = 2N\theta e^{-\frac{2\rho\theta}{N-1}}$.
  Multiplying by the numerator $-2$ gives $-4N\theta e^{-\frac{2\rho\theta}{N-1}}$ rather than
  $-2\theta(N+1)e^{-\frac{2\rho\theta}{N-1}}$, which differ whenever $N \neq 1$ (and hence for every
  odd $N \ge 3$ and $\theta \neq 0$). Note that the statement of Theorem 3.1 itself (lines
  1057–1064) is written symbolically in terms of $g$ and $g'$ without expanding $g'(0)$, so
  Theorem 3.1 holds verbatim when $g'$ denotes the exact derivative of $g$ (matching the Linear
  numerical columns in Tables 4–7).
- **Formal counterexample**:
  `Papers.arxiv_2104_13350.deriv_oddLogitG_zero_ne_paper` in
  `Papers/arxiv_2104_13350/OddApproximations.lean` proves
  `deriv (oddLogitG N ρ θ) 0 ≠ oddLogitGDerivZeroPaper N ρ θ` for all $N \ge 3$ and $\theta \neq 0$,
  and `Papers.arxiv_2104_13350.erratum_oddLogitGDeriv_zero_counterexample` in
  `Papers/arxiv_2104_13350/Benchmarks.lean` instantiates $(N, \rho, \theta) = (3, 10, 1)$, proving
  $$
  g'(0) = \frac{-12 e^{-10}}{(4 + 2 e^{-10})^2} \neq \frac{-8 e^{-10}}{(4 + 2 e^{-10})^2}.
  $$
- **Amended declarations**:
  `Papers.arxiv_2104_13350.oddLogitGDeriv`,
  `Papers.arxiv_2104_13350.hasDerivAt_oddLogitG`,
  `Papers.arxiv_2104_13350.deriv_oddLogitG`,
  `Papers.arxiv_2104_13350.oddLogitGDeriv_zero`,
  `Papers.arxiv_2104_13350.oddLinearApproxL1`, and
  `Papers.arxiv_2104_13350.oddLinearApproxL1_solves` in
  `Papers/arxiv_2104_13350/OddMultiQueue.lean` and
  `Papers/arxiv_2104_13350/OddApproximations.lean`.

## Source & Attribution

- **Title**: *Queues with Updating Information: Finding the Amplitude of Oscillations*
- **Author(s)**: Philip Doldo and Jamol Pender (Cornell University)
- **Copyright**: Copyright © 2021 Philip Doldo, Jamol Pender (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13350 (`arXiv:2104.13350v1`, submitted 2021-04-27);
  DOI: https://doi.org/10.1142/S0218127422300063; Published in *International Journal of
  Bifurcation and Chaos* (`10.1142/S0218127422300063`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_13350.lean` and
  `Papers/arxiv_2104_13350/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from `arXiv:2104.13350v1` (including repaired statements and
  formalization notes for three typographical/algebraic discrepancies documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, differential and recurrence equations, bifurcation thresholds,
fixed-point characterizations, Taylor approximations, amplitude upper bounds, multi-queue
reductions, asymptotic scaling results, and analytical parameter benchmarks in Sections 2 and 3 of
`arXiv:2104.13350v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, imported megatheorems, or conditional
conjecture hypotheses.

- **Included**:
  - Section 2 (`Defs.lean`, `Model.lean`): sawtooth update time
    $\Phi(t, \Delta) = \lfloor t / \Delta \rfloor \Delta$, critical delay $\Delta_{\mathrm{cr}}$
    and strict monotonicity in $N$, transversal stability multiplier, multinomial logit customer
    choice (`Finset.softmax`), Lemma 2.1 linear ODE closed form and uniqueness, the $N$-queue and
    $2$-queue FDE systems, piecewise closed-form trajectory construction, discrete grid recurrence,
    global existence and uniqueness, exact continuous-time exponential relaxation of total queue
    length to $\rho = \lambda / \mu$, and nonnegativity invariance.
  - Section 2.1 (`TwoQueueLogit.lean`, `TwoQueueApproximations.lean`, `TwoQueueFixedPoint.lean`,
    `TwoQueueDynamics.lean`): exact $2\Delta$-periodic and asymptotic even-grid characterizations
    of the two-queue steady-state amplitude (Theorem 2.2), supercritical existence and uniqueness of
    $L^* \in (0, \rho / 2)$ for $\lambda\theta / (2\mu) > 1$ and $\Delta > \Delta_{\mathrm{cr}}$,
    global convergence to $(\rho / 2, \rho / 2)$ for $\Delta \le \Delta_{\mathrm{cr}}$, closed-form
    first-order and second-order Taylor approximations about $0$ (Theorems 2.3 and 2.4), the
    equilibrium Taylor expansion remark at $\rho / 2$, and the linear-approximation upper bound
    $A \le A_1$ (proved in strict form $A < A_1$ whenever $A > 0$, Theorem 2.5).
  - Section 3 (`EvenMultiQueue.lean`, `OddMultiQueue.lean`, `OddApproximations.lean`): general
    $N$-queue alternating $2N$-equation system and its equivalence with $2\Delta$-periodic FDE
    trajectories, Section 3.1 balanced $(N/2, N/2)$ reduction for even $N \ge 2$ to the two-queue
    model with arrival rate $\lambda^* = 2\lambda / N$ (including supercritical periodic solution
    existence and large-$N$ amplitude decay), Section 3.2 asymmetric $((N+1)/2, (N-1)/2)$
    four-equation and reduced two-equation systems for odd $N \ge 3$, supercritical periodic
    solution existence, the exact $(N+1)/(N-1)$ amplitude ratio and $O(1/N)$ decay remark as
    $N \to \infty$, and Theorem 3.1 closed-form linear approximations $A_1^{(1)}, A_2^{(1)}$ with
    strict denominator positivity and large-$N$ decay.
  - Parameter regime benchmarks (`Benchmarks.lean`): analytical verification of the paper's
    numerical parameter regime ($\lambda = 10, \mu = 1, \theta = 1$ for $N = 2, 4, 3$) and concrete
    counterexamples for the three statement discrepancies in `## Formalization Notes`.
- **Outside formal scope**:
  - Empirical floating-point numerical comparison tables and simulated trajectory/bar plots
    (Tables 1–7 and Figures 1–29).
  - Qualitative future-work discussions in Section 4, including the numerically observed secondary
    delay threshold for $N = 3$ where one queue oscillates with zero amplitude (Figure 18).

## Mathematical Overview

For $N$ parallel infinite-server queues with total arrival rate $\lambda > 0$, service rate
$\mu > 0$, logit sensitivity $\theta > 0$, and update period $\Delta > 0$, queue lengths
$q : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R})$ satisfy on $[0, \infty)$:

$$
\dot{q}_i(t) = \lambda \frac{\exp(-\theta q_i(\Phi(t, \Delta)))}{\sum_{j=1}^N \exp(-\theta q_j(\Phi(t, \Delta)))} - \mu q_i(t),
\qquad \Phi(t, \Delta) = \left\lfloor \frac{t}{\Delta} \right\rfloor \Delta.
$$

On each update interval $[k\Delta, (k+1)\Delta)$, the delayed routing weights remain constant,
reducing each coordinate to an inhomogeneous linear ODE (`ProbabilityTheory.affineRelaxationFrom`).
The total queue length $\sum_i q_i(t)$ relaxes exponentially to $\rho = \lambda / \mu$. When
$\frac{\lambda\theta}{\mu N} > 1$ and $\Delta > \Delta_{\mathrm{cr}}$, the symmetric equilibrium
$q_i \equiv \frac{\rho}{N}$ loses stability across the discrete update step (`transversalMultiplier < -1`),
giving rise to $2\Delta$-periodic oscillations whose extrema and amplitudes are governed by nonlinear
fixed-point equations and approximated in closed form by Taylor expansions around $L = 0$.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2104.13350v1`) | Module | Key Declarations (`Papers.arxiv_2104_13350.*`) |
|:--- |:--- |:--- |
| Section 2 & Lemma 2.1 (``): update time, $\Delta_{\mathrm{cr}}$, logit routing, linear ODE | `Papers/arxiv_2104_13350/Defs.lean` | `updateTime`, `criticalDelay`, `criticalDelay_strictMono_dim`, `transversalMultiplier`, `logitChoice`, `ode_soln_eq_explicit`, `ode_soln_unique`, `ode_soln_iff` |
| Section 2, FDE system `(2.1)`–`(2.2)`, interval & step equations `(2.5)`–`(2.6)`, conservation | `Papers/arxiv_2104_13350/Model.lean` | `IsUpdatingQueueSol`, `IsUpdatingQueueSol.eq_on_Icc`, `updatingQueueStep`, `updatingQueueTraj`, `isUpdatingQueueSol_updatingQueueTraj`, `IsUpdatingQueueSol.sum_sub_rho_eq_exp`, `IsUpdatingQueueSol.nonneg_of_nonneg` |
| Section 2.1, scalar two-queue logit $f$, hyperbolic derivatives, concavity | `Papers/arxiv_2104_13350/TwoQueueLogit.lean` | `twoQueueLogit`, `twoQueueLogitDeriv`, `twoQueueLogitSecondDeriv`, `hasDerivAt_twoQueueLogit`, `iteratedDeriv_two_twoQueueLogit`, `strictConcaveOn_twoQueueLogit_Iic`, `twoQueueLogit_lt_linear_of_pos_le_half_rho` |
| Section 2.1, Theorems 2.3, 2.4, Remark & Theorem 2.5 (Taylor approximations & upper bound) | `Papers/arxiv_2104_13350/TwoQueueApproximations.lean` | `linearApproxL`, `linearApproxAmplitude`, `linearApproxL_solves`, `linearApproxAmplitude_eq`, `quadraticApproxL`, `quadraticApproxL_solves`, `equilibriumLinearSol_eq_half_rho`, `amplitude_lt_linearApproxAmplitude`, `amplitude_le_linearApproxAmplitude` |
| Section 2.1, Theorem 2.2 (``, ``) algebraic fixed point & bifurcation | `Papers/arxiv_2104_13350/TwoQueueFixedPoint.lean` | `twoQueueStepMap`, `IsTwoQueueAlternatingPair`, `twoQueueDiffStep`, `existsUnique_twoQueueFixedPt_Iio_half_rho`, `equilibriumTaylor_eq_half_rho_of_supercritical`, `twoQueueSteadyStateMin`, `twoQueueSteadyStateAmplitude` |
| Section 2.1, Theorem 2.2 continuous-time periodic FDE, asymptotic limits & global stability | `Papers/arxiv_2104_13350/TwoQueueDynamics.lean` | `IsUpdatingQueueSol.periodic_extrema_and_amplitude`, `twoQueuePeriodicSol_spec`, `IsUpdatingQueueSol.twoQueue_periodic_characterization`, `IsUpdatingQueueSol.twoQueue_tendsto_even_grid`, `IsUpdatingQueueSol.tendsto_equilibrium_of_subcritical`, `twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude` |
| Section 3 & Section 3.1, $2N$-system `(3.2)`–`(3.3)` & even-$N$ reduction `(3.4)` | `Papers/arxiv_2104_13350/EvenMultiQueue.lean` | `IsAlternatingStepPair`, `isAlternatingStepPair_iff_exists_periodic_sol`, `twoClusterVec`, `evenHalfFinset`, `isUpdatingQueueSol_twoCluster_of_even`, `isAlternatingStepPair_twoClusterVec_even_iff`, `exists_evenPeriodicSol_of_even`, `tendsto_evenLinearApproxAmplitude_atTop` |
| Section 3.2, odd-$N$ cluster systems `(3.6)`–`(3.13)` & supercritical periodic solutions | `Papers/arxiv_2104_13350/OddMultiQueue.lean` | `oddMajorityFinset`, `IsOddFourEqSystem`, `IsOddFourEqSystem.weighted_sum`, `oddLogitG`, `oddLogitGDeriv`, `IsOddTwoEqSystem`, `isOddFourEqSystem_iff_isOddTwoEqSystem`, `oddClusterPeriodic_extrema_and_amplitude`, `exists_oddFourEqSystem_supercritical`, `exists_oddPeriodicSol_of_odd` |
| Section 3.2, amplitude-ratio remark & Theorem 3.1 (``–``) | `Papers/arxiv_2104_13350/OddApproximations.lean` | `odd_amplitude_ratio`, `tendsto_odd_exact_amplitudes_atTop`, `oddLogitGDeriv_zero`, `oddLinearApproxDenom_pos`, `oddLinearApproxL1_solves`, `oddLinearApproxAmp1_eq`, `oddLinearApproxAmp2_eq_mul_amp1`, `tendsto_oddLinearApproxAmp1_atTop`, `tendsto_oddLinearApproxAmp2_atTop` |
| Parameter benchmarks ($\lambda = 10, \mu = 1, \theta = 1$) & discrepancy counterexamples | `Papers/arxiv_2104_13350/Benchmarks.lean` | `twoQueue_supercritical_benchmark`, `evenMultiQueue_supercritical_benchmark`, `oddMultiQueue_supercritical_benchmark`, `erratum_criticalDelay_condition_counterexample`, `erratum_quadraticApproxLPaper_counterexample`, `erratum_oddLogitGDeriv_zero_counterexample` |
