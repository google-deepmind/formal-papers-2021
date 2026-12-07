# Global Dynamical Behaviours and Periodicity of a Certain Quadratic-Rational Difference Equation with Delay (`arXiv:2112.09983`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2112.09983v1` (*Global Dynamical Behaviours and Periodicity of a Certain Quadratic-Rational Difference Equation with Delay*, by Erkan Taşdemir, Melih Göcen, and Yüksel Soykan).

## Formalization Notes

Formalization notes identified in `main.tex` (`arXiv:2112.09983v1`) during formalization in `Papers/arxiv_2112_09983/`, together with compiling counterexamples and adjusted formulations.

---

### 1. Theorem 6 (Section 2, lines 312–379): Index Range of the Lower Bound $y_n > 1$ and Delay-Step Comparison

- **Source statement & proof (`main.tex`, lines 315–320, 337–378)**:
  1. Theorem 6 displays
     $$1 < y_n \le \frac{1}{1-p} + \sqrt[m+1]{p^n} \sum_{j=1}^{m+1} c_j \left(e^{\frac{2\pi i}{m+1}(j-1)}\right)^n \quad \text{for } n \in \{0, 1, 2, \dots\}.$$
  2. In the proof (lines 337–378), the authors invoke the two-step comparison theorem (Theorem 5) for the $(m+1)$-step delay recurrence $u_{n+1} = 1 + p u_{n-m}$ and write $y_{n+1} - u_{n+1} \le p(y_n - u_n)$ (line 375).
- **Why it fails**:
  1. Positive solutions $\{y_n\}_{n=-m}^{\infty}$ require only $y_{-m}, \dots, y_0 > 0$. Setting $y_0 \in (0, 1]$ gives $y_0 \le 1$, so $1 < y_n$ fails at $n = 0$.
  2. For $m \ge 1$, the upper-comparison step satisfies $y_{n+1} - u_{n+1} = p(y_{n-m}/y_n^2 - u_{n-m}) \le p(y_{n-m} - u_{n-m})$ (involving lag $n - m$, not $n$), and arbitrary linear combinations $\sum_{j=1}^{m+1} c_j \lambda_j^n$ of roots of $\lambda^{m+1} - p = 0$ need not even be real-valued unless the coefficients $c_j$ are chosen via the discrete Fourier transform of the initial block $\{y_{-m}, \dots, y_0\}$.
- **Counterexample & formalized repair**:
  - `Papers/arxiv_2112_09983/Boundedness.lean` (`exists_isReducedRatDelaySol_not_one_lt_zero`) constructs a positive solution of $y_{n+1} = 1 + \frac{1}{2}\frac{y_{n-1}}{y_n^2}$ with $y_0 = 1/2 \le 1$, and `exists_coeff_not_fourier_upper_bound` shows that arbitrary coefficients $c_j$ fail the upper bound.
  - `Papers/arxiv_2112_09983/Basic.lean` (`IsReducedRatDelaySol.one_lt_nat`) establishes $1 < y_n$ for all $n \ge 1$.
  - `Papers/arxiv_2112_09983/Boundedness.lean` (`IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound`) proves the sharp bound for all $n \ge 1$ using the $(m+1)$-step monotone lag comparison (`Dynamics.le_of_monotone_int_lag_comparison`) and the explicit DFT coefficients `fourierComparisonCoeff`.

---

### 2. Theorem 7 (Section 3, lines 387–395): Non-Oscillating Monotone Solutions and Initial-Block Semi-Cycles

- **Source statement (`main.tex`, lines 387–395)**:
  States that for *every* positive solution $\{y_n\}_{n=-m}^{\infty}$ of Eq. (11), (i) every semi-cycle has at most $m$ terms and (ii) every solution oscillates about the positive equilibrium $\bar{y}$.
- **Why it fails**:
  When the characteristic equation $\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2} = 0$ admits a positive root $\lambda_1 \in (0, 1)$, there exist non-equilibrium monotone positive solutions staying strictly below $\bar{y}$ for all $n \ge -m$. Such a solution has an infinite negative semi-cycle starting at $N = -m$ and never oscillates about $\bar{y}$.
- **Counterexample & formalized repair**:
  - `Papers/arxiv_2112_09983/Oscillation.lean` (`exists_nonOscillating_isReducedRatDelaySol` and `exists_nonOscillating_isQuadRatDelaySol`) constructs a non-equilibrium monotone positive solution at $m = 1, p = 4/9$ ($\bar{y} = 4/3$) via nested compact intervals and the intermediate value theorem, satisfying $1 \le y_k < \bar{y}$ strictly for all $k \ge -1$ and hence `¬ OscillatesAbout y (reducedRatEq (4 / 9))`.
  - `Papers/arxiv_2112_09983/Oscillation.lean` (`IsReducedRatDelaySol.posSemicycle_length_le` and `IsReducedRatDelaySol.negSemicycle_length_le`) proves the sharp $m$-term semi-cycle bound for interior semi-cycles, while `IsReducedRatDelaySol.odd_delay_oscillates_about_eq` and `IsQuadRatDelaySol.odd_delay_alternating_and_oscillates` establish oscillation about $\bar{y}$ under the odd-delay alternating initial-block hypothesis of Theorem 8.

---

### 3. Theorem 8 (Section 3, lines 415–424): Initial-Block Boundary Case $y_{-m} = \bar{y}$ and the $0 \le N$ Restriction

- **Source statement (`main.tex`, lines 415–424)**:
  Assumes $m$ is odd and $y_{-m}, y_{-m+2}, \dots, y_{-1} \le \bar{y}$ and $y_{-m+1}, y_{-m+3}, \dots, y_0 > \bar{y}$ (Eq. (13)), and concludes that every semi-cycle of Eq. (11) has length one.
- **Why the restriction is needed**:
  Allowing equality $y_{-m} = \bar{y}$ in Eq. (13) permits an initial positive semi-cycle of length $2$ starting at $N = -m$: since $\bar{y} \ge \bar{y}$ and $y_{-m+1} > \bar{y}$ (for instance when $m = 1$, $y_{-1} = \bar{y}, y_0 > \bar{y}$, and $y_1 < \bar{y}$), the block $\{-m, -m+1\}$ forms a positive semi-cycle of length $2$.
- **Formalized clarification**:
  - `Papers/arxiv_2112_09983/Oscillation.lean` (`IsReducedRatDelaySol.odd_delay_alternating_bounds`) proves strict alternation $y_{2n} > \bar{y}$ and $y_{2n+1} < \bar{y}$ for all $n \in \mathbb{N}$, and `IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one` and `IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one` establish that every semi-cycle starting at $0 \le N$ has length one.

---

### 4. Theorem 13 (Section 6, lines 605–649): Sign Reversal in the Error Recurrence and Failure of Ratio Convergence for Complex-Conjugate Dominant Roots

- **Source statement & proof (`main.tex`, lines 605–649)**:
  1. In lines 628–647, the proof writes $e_n = y_n - \bar{y}$ and claims $e_{n+1} + p_n e_n + q_n e_{n-m} = 0$ with
     $$p_n = -\frac{p(y_n + \bar{y})}{\bar{y} y_n^2} \to -\frac{2p}{\bar{y}^2}, \qquad q_n = \frac{p}{y_n^2} \to \frac{p}{\bar{y}^2}.$$
  2. The theorem states that for *every* solution of Eq. (11) and any root $\lambda_j$ of the characteristic equation $\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2} = 0$ (Eq. (22)),
     $$\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right| = |\lambda_j| \quad \text{and} \quad \limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda_j|.$$
- **Why it fails**:
  1. Rearranging line 625 ($y_{n+1} - \bar{y} = -\frac{p(y_n + \bar{y})}{\bar{y} y_n^2}(y_n - \bar{y}) + \frac{p}{y_n^2}(y_{n-m} - \bar{y})$) into $e_{n+1} + p_n e_n + q_n e_{n-m} = 0$ gives the **opposite** signs:
     $$p_n = +\frac{p(y_n + \bar{y})}{\bar{y} y_n^2} \to +\frac{2p}{\bar{y}^2}, \qquad q_n = -\frac{p}{y_n^2} \to -\frac{p}{\bar{y}^2},$$
     matching Eq. (20) (line 513).
  2. For the constant equilibrium $y_n \equiv \bar{y}$, $e_n = 0$ for all $n$, so the ratio $(y_{n+1} - \bar{y})/(y_n - \bar{y})$ is $0/0$ and $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = 0 \ne |\lambda_j|$.
  3. Even for non-equilibrium solutions, Poincaré's theorem (Theorem 3, lines 240–255) requires the characteristic roots to have **pairwise distinct moduli** ($|\lambda_i| \ne |\lambda_j|$ for $i \ne j$). When $m = 2$ and $p = 4/9 \in (0, 1/2)$, the positive equilibrium is $\bar{y} = 4/3$, so $2p/\bar{y}^2 = 1/2$ and $p/\bar{y}^2 = 1/4$. The characteristic polynomial
     $$\lambda^3 + \frac{1}{2}\lambda^2 - \frac{1}{4} = \left(\lambda - \frac{1}{2}\right)\left(\lambda^2 + \lambda + \frac{1}{2}\right)$$
     has roots $\lambda_1 = 1/2$ and $\mu, \bar{\mu} = \frac{-1 \pm i}{2}$ of equal modulus $1/\sqrt{2} > 1/2$. A non-equilibrium solution governed by $\mu, \bar{\mu}$ oscillates as $\operatorname{Re}(c\,\mu^n)$, causing $\left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|$ to diverge while $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = 1/\sqrt{2}$.
- **Counterexample & formalized repair**:
  - `Papers/arxiv_2112_09983/RateCounterexample.lean` (`exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio`) constructs an explicit non-equilibrium positive solution of `IsReducedRatDelaySol (4 / 9) 2` (`m = 2, p = 4/9`) that converges to $\bar{y} = 4/3$ with Pituk root-test rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = 1/\sqrt{2}$, and proves that $\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|$ does not exist.
  - `Papers/arxiv_2112_09983/RateOfConvergence.lean` establishes:
    - the corrected error recurrence (`IsReducedRatDelaySol.err_step_identity`) and coefficient limits (`tendsto_reducedRatErrCoeff`);
    - Pituk's root-test rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda|$ for every non-equilibrium solution converging to $\bar{y}$ (`IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto`, unconditionally for $0 < p \le 1/2$ in `pituk_limsup_abs_err_rpow_of_le_half`, and on $0 < p < 3/4$ under Conjecture 12 in `pituk_limsup_abs_err_rpow_of_conjecture`);
    - Poincaré's consecutive error-ratio limit $\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right| = |\lambda|$ when the characteristic roots have pairwise distinct moduli (`IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli`), and unconditionally for $m = 1$ (`IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one`).

## Source & Attribution

- **Title**: *Global Dynamical Behaviours and Periodicity of a Certain Quadratic-Rational Difference Equation with Delay*
- **Author(s)**: Erkan Taşdemir, Melih Göcen, Yüksel Soykan
- **Copyright**: Copyright © 2021 Erkan Taşdemir, Melih Göcen, Yüksel Soykan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09983 (`arXiv:2112.09983v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper investigates positive solutions $\{x_n\}_{n=-m}^{\infty}$ of the higher-order quadratic-rational delay difference equation
$$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}, \qquad n = 0, 1, 2, \dots,$$
where $A, B \in (0, \infty)$ and $m \in \mathbb{N}$. Under the change of variables $y_n = x_n / A$ and $p = B / A^2 > 0$, this reduces to the one-parameter normal form
$$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}, \qquad n = 0, 1, 2, \dots,$$
which admits a unique positive equilibrium $\bar{y} = \frac{1 + \sqrt{1 + 4p}}{2}$ (corresponding to $\bar{x} = \frac{A + \sqrt{A^2 + 4B}}{2}$). The formalization covers boundedness via discrete Fourier comparison sums, semi-cycle length bounds and oscillation for odd delays, non-existence of prime period-two solutions for even delays and explicit construction of prime period-two solutions for odd delays, local asymptotic stability on $p \in (0, 3/4)$ via Clark's criterion, global asymptotic stability on $p \in (0, 1/2]$ (as well as conditional global asymptotic stability on $p \in (0, 3/4)$ assuming Conjecture 12), and exponential convergence rates via Pituk's root-test theorem and Poincaré's ratio theorem—alongside explicit counterexamples to overbroad claims in the source preprint (see `## Formalization Notes`).

## Module Map

### `Papers/arxiv_2112_09983/` (`namespace Papers.arxiv_2112_09983`)

- `Papers/arxiv_2112_09983.lean`: Root export module re-exporting all seven formalization modules below.
- `Papers/arxiv_2112_09983/Basic.lean`: Step maps (`quadRatStep`, `reducedRatStep`), positive solution predicates (`IsQuadRatDelaySol`, `IsReducedRatDelaySol`), scaling equivalence (`isReducedRatDelaySol_div_iff`, `isQuadRatDelaySol_mul_iff`), unique positive equilibria (`reducedRatEq`, `quadRatEq`), backward uniqueness from equilibrium, and canonical `ℤ → ℝ` orbit constructors (`reducedRatOrbit`, `quadRatOrbit`).
- `Papers/arxiv_2112_09983/Boundedness.lean`: Linear delay comparison sequence (`linearDelayUpperSeq`), discrete Fourier comparison coefficients and sums (`fourierComparisonCoeff`, `fourierComparisonSum`), lower and upper bounds on $y_n$ and $x_n$ for $0 < p < 1$ (Theorem 6), and counterexamples at $n = 0$ and for arbitrary Fourier coefficients.
- `Papers/arxiv_2112_09983/Oscillation.lean`: Positive and negative semi-cycles (`IsPosSemicycleOn`, `IsNegSemicycleOn`), oscillation about an equilibrium (`OscillatesAbout`), the $m$-term semi-cycle bound (Theorem 7), non-oscillating monotone solutions (`exists_nonOscillating_isReducedRatDelaySol`, `exists_nonOscillating_isQuadRatDelaySol`), and length-one alternating semi-cycles for odd $m$ (Theorem 8).
- `Papers/arxiv_2112_09983/Periodicity.lean`: Prime period-two definitions (`IsPrimeTwoPeriodicOn`, `IsEventuallyPrimeTwoPeriodic`), non-existence of prime period-two solutions for even $m$ (Theorem 9), and explicit prime period-two solutions for odd $m$ (`oddDelayPeriodTwoSeq`).
- `Papers/arxiv_2112_09983/Stability.lean`: Linearization coefficients (`reducedRatLinCoeff`), Fréchet derivative of `reducedRatStep` (`hasFDerivAt_reducedRatStep_eq`), local asymptotic stability for $0 < p < 3/4$ (Theorem 10), global asymptotic stability for $0 < p \le 1/2$ (Theorem 11), Conjecture 12 (`TasdemirGocenSoykanConjecture`), and conditional global asymptotic stability on $0 < p < 3/4$.
- `Papers/arxiv_2112_09983/RateOfConvergence.lean`: Error sequence (`reducedRatErrSeq`) and asymptotic linear coefficients (`reducedRatErrCoeff`, `reducedRatErrLimitCoeff`), Pituk root-test convergence rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda|$ (Theorem 13, root-test half), and Poincaré consecutive error-ratio convergence $\lim_{n \to \infty} |(y_{n+1} - \bar{y}) / (y_n - \bar{y})| = |\lambda|$ under distinct root moduli and for $m = 1$ (Theorem 13, ratio half).
- `Papers/arxiv_2112_09983/RateCounterexample.lean`: Explicit non-equilibrium positive solution at $m = 2$, $p = 4/9 \in (0, 1/2)$ (`exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio`) converging to $\bar{y} = 4/3$ with Pituk root-test rate $1/\sqrt{2}$ whose consecutive error ratio fails to converge.

### Supporting Reusable Theory in `PaperLib/`

- `PaperLib/Dynamics/DifferenceEquation/Clark.lean`: Lag-ordered linear delay recurrences (`Dynamics.IsLagSolution`), shift maps (`Dynamics.lagShiftMap`), Clark companion matrices (`Matrix.clarkCompanion`), Clark's local asymptotic stability theorem (`Dynamics.isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one`, `Dynamics.isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one`), and monotone lag comparison principles (`Dynamics.le_of_monotone_int_lag_comparison`, `Dynamics.le_of_monotone_twoStep_comparison`).
- `PaperLib/Dynamics/DifferenceEquation/PerronRootTest.lean`: Asymptotically constant higher-order linear difference equations (`Dynamics.IsLinearLagSolution`), companion matrix perturbation (`Dynamics.companionOfCoeff`, `Dynamics.pertMatrixOfCoeff`), and Pituk's root-test theorem (`Dynamics.pituk_limsup_norm_rpow_of_isLinearLagSolution`, `Dynamics.pituk_limsup_abs_rpow_of_isLinearLagSolution_real`).
- `PaperLib/Dynamics/DifferenceEquation/PoincarePerron.lean`: Poincaré's ratio theorem for asymptotically constant higher-order linear difference equations when characteristic roots have distinct moduli (`Dynamics.poincare_ratio_of_isLinearLagSolution_of_root_ne_zero`, `Dynamics.poincare_ratio_of_isLinearLagSolution`, `Dynamics.poincare_ratio_of_isLinearLagSolution_real`).

## Source Correspondence (`arXiv:2112.09983v1`)

| Source Result (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Eq. (5) (Section 1, line 171) | `quadRatStep`, `IsQuadRatDelaySol`, `quadRatOrbit` (`Basic.lean`) |
| Definition 1 (Linearized equation, Section 1, lines 205–212) | `Dynamics.IsLagSolution`, `Matrix.clarkCompanion` (`Clark.lean`) |
| Theorem 2 (Clark's theorem, Section 1, lines 214–222) | `Dynamics.isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one`, `Dynamics.isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one` (`Clark.lean`) |
| Theorem 3 (Poincaré's theorem, Section 1, lines 240–255) | `Dynamics.poincare_ratio_of_isLinearLagSolution_real` (`PoincarePerron.lean`) |
| Theorem 4 (Perron–Pituk root-test theorem, Section 1, lines 260–269) | `Dynamics.pituk_limsup_abs_rpow_of_isLinearLagSolution_real` (`PerronRootTest.lean`) |
| Theorem 5 (Bilgin–Kulenović comparison, Section 1, lines 271–288) | `Dynamics.le_of_monotone_twoStep_comparison`, `Dynamics.le_of_monotone_int_lag_comparison` (`Clark.lean`) |
| Eq. (11) (Section 1, lines 291–305) | `reducedRatStep`, `IsReducedRatDelaySol`, `isReducedRatDelaySol_div_iff`, `reducedRatEq`, `quadRatEq` (`Basic.lean`) |
| Theorem 6 (Boundedness, Section 2, lines 312–322) | `IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound`, `IsReducedRatDelaySol.bddAbove_and_liminf_gt_one`, `IsQuadRatDelaySol.exists_bounds` (`Boundedness.lean`) |
| Theorem 7 (Semi-cycle length $\le m$ & oscillation, Section 3, lines 387–395) | `IsReducedRatDelaySol.posSemicycle_length_le`, `IsReducedRatDelaySol.negSemicycle_length_le`, `exists_nonOscillating_isReducedRatDelaySol` (`Oscillation.lean`) |
| Theorem 8 (Odd $m$, length-one semi-cycles, Section 3, lines 415–424) | `IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one`, `IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one`, `IsReducedRatDelaySol.odd_delay_oscillates_about_eq`, `IsQuadRatDelaySol.odd_delay_alternating_and_oscillates` (`Oscillation.lean`) |
| Theorem 9 (Even $m$, no prime period-two solutions, Section 4, lines 449–452) | `IsReducedRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`, `IsReducedRatDelaySol.not_isPrimeTwoPeriodicOn_of_even`, `IsQuadRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`, plus odd-$m$ construction `exists_isPrimeTwoPeriodicOn_of_odd` (`Periodicity.lean`) |
| Theorem 10 (Local stability for $0 < p < 3/4$, Section 5, lines 522–526) | `isLocallyAsymptoticallyStable_reducedRatEq`, `isLocallyAsymptoticallyStable_quadRatEq` (`Stability.lean`) |
| Theorem 11 (Global stability for $0 < p < 1/2$, Section 5, lines 560–563) | `isGloballyAsymptoticallyStable_reducedRatEq`, `isGloballyAsymptoticallyStable_reducedRatEq_of_le_half`, `isGloballyAsymptoticallyStable_quadRatEq` (`Stability.lean`) |
| Conjecture 12 (Global stability for $1/2 \le p < 3/4$, Section 5, lines 594–598) | `TasdemirGocenSoykanConjecture`, `isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture` (`Stability.lean`) |
| Theorem 13 (Rate of convergence, Section 6, lines 605–618) | `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto`, `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`, `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_conjecture`, `IsQuadRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`, `IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli`, `IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one` (`RateOfConvergence.lean`), and `exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio` (`RateCounterexample.lean`) |

## Verification & Scope

- Every theorem and lemma in `Papers/arxiv_2112_09983/` and `PaperLib/Dynamics/DifferenceEquation/` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Open Conjecture 12 (global asymptotic stability on $1/2 \le p < 3/4$) is formalized as an explicit `Prop` hypothesis (`TasdemirGocenSoykanConjecture`) and passed explicitly to the conditional global stability and convergence-rate corollaries on $0 < p < 3/4$; all results on $0 < p \le 1/2$ are unconditional.
- Mathematical overclaims, sign discrepancies, and boundary restrictions in `arXiv:2112.09983v1` (Theorems 6, 7, 8, and 13) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.
