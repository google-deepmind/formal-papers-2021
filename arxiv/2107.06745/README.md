# Smoothness of Class $C^2$ of Nonautonomous Linearization without Spectral Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nestor Jara, *"Smoothness of class $C^2$ of nonautonomous linearization without spectral conditions"*, *Journal of Dynamics and Differential Equations* (2022), DOI `10.1007/s10884-022-10207-5`, `arXiv:2107.06745` (`arXiv:2107.06745v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies and precision notes encountered while formalizing Nestor Jara, *"Smoothness of class $C^2$ of nonautonomous linearization without spectral conditions"*, *Journal of Dynamics and Differential Equations* (2022), DOI `10.1007/s10884-022-10207-5`, `arXiv:2107.06745` (`arXiv:2107.06745v1`, `main.tex`).

### 1. Decay Exponent Hypothesis $\varepsilon_0 > \varepsilon_1 - \lambda$ in Corollary 4.6 and Theorem 5.8

- **Source location**: `main.tex`, Corollary 4.6 (lines 522–558) and Theorem 5.8 (lines 772–820).
- **Note**: Both statements assume a nonuniform exponential dichotomy
  $$\lVert X(t, s)P(s)\rVert \le C e^{-\lambda(t - s) + \varepsilon_1 s} \quad (t \ge s \ge 0), \qquad \lVert X(t, s)Q(s)\rVert \le C e^{\lambda(t - s) + \varepsilon_1 s} \quad (0 \le t \le s)$$
  with $C, \lambda, \varepsilon_1 > 0$, together with $|f(s, u)| \le \kappa e^{-\varepsilon_0 s}$ and $\lVert \partial_u f(s, u)\rVert \le \nu e^{-\varepsilon_1 s}$, under the decay inequality $\varepsilon_0 > \varepsilon_1 - \lambda$. While $\varepsilon_0 > \varepsilon_1 - \lambda$ ensures convergence of the improper integral
  $$\int_t^\infty C e^{\lambda(t - s) + \varepsilon_1 s} \kappa e^{-\varepsilon_0 s}\,ds = \frac{C\kappa}{\lambda + \varepsilon_0 - \varepsilon_1} e^{(\varepsilon_1 - \varepsilon_0)t}$$
  at each fixed $t \ge 0$, when $\varepsilon_0 < \varepsilon_1$ this bound grows exponentially as $t \to \infty$ instead of being uniformly bounded by a constant $\mathfrak{p} < \infty$ over $t \in \mathbb{R}^+$ as required by condition **(c2)** (`main.tex` lines 114–115).
- **Compiling counterexamples**:
  - `Papers.arxiv_2107_06745.not_isTopologicallyEquivalentOn_of_lt_exp_decay` (`Papers/arxiv_2107_06745/FirstOrderSmoothness.lean`) constructs the $2$-dimensional linear system $\dot{x} = 4 x$ ($M = 4$) with $P(t) = 0$, $Q(t) = I$, $C = 1$, $\lambda = 6$, $\varepsilon_1 = 2$, and smooth perturbation $f(s, u) = e^s e_0$ ($\kappa = 1$, $\varepsilon_0 = -1 > \varepsilon_1 - \lambda = -4$, $\lVert \partial_u f(s, u)\rVert = 0 \le \nu e^{-2s}$ for all $\nu > 0$). All hypotheses of Corollary 4.6 hold, yet every solution of $\dot{y} = 4 y + e^s e_0$ has first coordinate $y_0(t) = (y_0(0) + \tfrac{1}{3})e^{4t} - \tfrac{1}{3}e^t$, so $|y_0(t)| \to \infty$ as $t \to \infty$. Thus $\dot{y} = A(t)y + f(t, y)$ admits no bounded solution on $[0, \infty)$ (whereas $x \equiv 0$ is bounded and $H(t, u) - u$ would have to be bounded), proving that the systems are not even $C^0$-topologically equivalent on $[0, \infty)$.
  - `Papers.arxiv_2107_06745.not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay` (`Papers/arxiv_2107_06745/SecondOrderSmoothness.lean`) extends the same system with $\varepsilon_2 = 10$ and $\zeta = 1$ (since $\partial_u^2 f \equiv 0$), satisfying $M < \lambda$, $3M < \lambda + \varepsilon_2$, $2M < \lambda + \varepsilon_2 - \varepsilon_1$, and $\varepsilon_0 > \varepsilon_1 - \lambda$, while failing $C^2$-topological equivalence on $[0, \infty)$.
- **Amended statements**: Strengthening $\varepsilon_0 > \varepsilon_1 - \lambda$ to $\varepsilon_1 \le \varepsilon_0$ ensures $e^{(\varepsilon_1 - \varepsilon_0)s} \le 1$ for all $s \ge 0$, which yields **(c2)** uniformly in $t \ge 0$ and restores $C^1$- and $C^2$-topological equivalence in `isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy`, `exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy`, `isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy`, `exists_isContDiffEquiv_two_of_nonuniformExpDichotomy`, and `exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps`.

### 2. Rate Condition $M + \mathfrak{v} < \lambda$ in Corollary 4.5

- **Source location**: `main.tex`, Corollary 4.5 (lines 498–519) and Section 2 standing assumption (lines 95–98).
- **Note**: Section 2 assumes $A : \mathbb{R}^+ \to \mathcal{M}_d(\mathbb{R})$ satisfies $\max\{\sup_{s \in \mathbb{R}^+} \lVert A(s)\rVert, \sup_{s \in \mathbb{R}^+} \lVert A^{-1}(s)\rVert\} = M > 1$ (which forces $d \ge 1$). Grönwall's inequality then gives $\lVert X(t, 0)\rVert \le e^{Mt}$ and $\lVert X(0, t)\rVert \le e^{Mt}$ for all $t \ge 0$. Because $P(0) + Q(0) = I \ne 0$, a uniform exponential dichotomy $\lVert X(t, s)P\rVert \le K e^{-\lambda(t - s)}$ ($t \ge s \ge 0$), $\lVert X(t, s)Q\rVert \le K e^{-\lambda(s - t)}$ ($0 \le t \le s$) implies $1 \le K e^{(M - \lambda)t}$ for all $t \ge 0$, forcing $\lambda \le M$. Hence the hypothesis $M + \mathfrak{v} < \lambda$ with $\mathfrak{v} > 0$ cannot be satisfied under the standing norm bound on $A$.
- **Witness and amended statement**:
  - `Papers.arxiv_2107_06745.not_exists_uniformExpDichotomy_lt_rate` (`Papers/arxiv_2107_06745/FirstOrderSmoothness.lean`) proves that no uniform exponential dichotomy with rate $\lambda > M$ exists under `IsUniformlyBoundedNonsingular A M`.
  - `Papers.arxiv_2107_06745.isContDiffTopologicallyEquivalentOn_one_of_expDichotomy` introduces exponential decay bounds $u(s) = u_0 e^{-\varepsilon_0 s}$ and $v(s) = v_0 e^{-\varepsilon_1 s}$ ($\varepsilon_0, \varepsilon_1 \ge 0$), relaxing the growth-integrability threshold to $M + v_0 < \lambda + \varepsilon_1$ and establishing a non-vacuous $C^1$-topological equivalence result.

### 3. Auxiliary Formalization Notes

- **Fixed-point naming in Section 3 (`main.tex` lines 179–199, 227–233, 335–369)**: In Step 1 of Theorem 3.2, $w^*$ is defined as the improper Green integral along $y(s, \tau, \eta)$ and $z^*$ as the Banach fixed point along $x(s, \tau, \xi) + z^*(s)$, whereas Step 2 writes both (3.7) and (3.8) with $+ w^*$ and Steps 5–6 swap $w^*$ and $z^*$. In `Papers/arxiv_2107_06745/TopologicalEquivalence.lean`, these two functions are named `auxW` (the Banach fixed point along $X(s, \tau)\xi + \mathrm{auxW}$) and `auxZ` (the improper Green integral $-\int_0^\infty \mathcal{G}(t, s)f(s, y(s, \tau, \eta))\,ds$), so that $H(t, \xi) = \xi + \mathrm{auxW}(t; (t, \xi))$ and $G(t, \eta) = \eta + \mathrm{auxZ}(t; (t, \eta))$.
- **Resonant denominator $2(M + \nu) - \varepsilon_2$ in Corollary 5.7 (`main.tex` lines 754–766)**: Dividing by $2(M + \nu) - \varepsilon_2$ requires $2(M + \nu) \ne \varepsilon_2$ (and $0 \le \varepsilon_1$ so that $\nu e^{-\varepsilon_1 r} \le \nu$ on $[0, \infty)$). Both the non-resonant formula (`norm_iteratedFDeriv_two_quasilinearSol_le_exp`) and the resonant case $2(M + \nu) = \varepsilon_2$ (`norm_iteratedFDeriv_two_quasilinearSol_le_exp_of_eq`) are formalized in `Papers/arxiv_2107_06745/SecondOrderSmoothness.lean`, and Theorem 5.8 estimates the integral uniformly without dividing by $2(M + \nu) - \varepsilon_2$.
- **Pointwise invertibility in Theorem 4.4 (`main.tex` lines 493–495)**: Plastock's global inverse theorem requires pointwise invertibility of $\partial_\eta G(\tau, \eta)$ alongside $C^1$ regularity and coercivity $\lVert G(\tau, \eta)\rVert \to \infty$ as $\lVert \eta\rVert \to \infty$; pointwise invertibility is proved in `isInvertible_fderiv_backwardConj` via the Duhamel variational equation and Green-splitting uniqueness.

## Source & Attribution

- **Title**: *Smoothness of class $C^2$ of nonautonomous linearization without spectral conditions*
- **Author(s)**: Nestor Jara
- **Copyright**: Copyright © 2021–2022 Nestor Jara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06745 (`arXiv:2107.06745`, `arXiv:2107.06745v1`); DOI: https://doi.org/10.1007/s10884-022-10207-5; *Journal of Dynamics and Differential Equations* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`main.tex`). No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 2–5 of `main.tex` (`arXiv:2107.06745v1`) are formalized in `namespace Papers.arxiv_2107_06745` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without spectral gap or nonresonance conditions.

During formalization, two subtle hypothesis discrepancies in the specialization corollaries of Sections 4 and 5 were identified, proved false via explicit $2$-dimensional counterexamples in Lean, and repaired with sharp conditions (see `## Formalization Notes` for full details):
- In **Corollary 4.6** and **Theorem 5.8**, the decay condition $\varepsilon_0 > \varepsilon_1 - \lambda$ guarantees convergence of the improper Green integral at fixed $t \ge 0$, but allows the bound to grow as $e^{(\varepsilon_1 - \varepsilon_0)t}$ when $\varepsilon_0 < \varepsilon_1$. Counterexamples `not_isTopologicallyEquivalentOn_of_lt_exp_decay` and `not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay` prove that topological equivalence fails when $\varepsilon_0 < \varepsilon_1$, while strengthening to $\varepsilon_1 \le \varepsilon_0$ restores $C^1$- and $C^2$-topological equivalence.
- In **Corollary 4.5**, combining the standing normalization $\max\{\sup_{s \ge 0} \lVert A(s)\rVert, \sup_{s \ge 0} \lVert A(s)^{-1}\rVert\} = M > 1$ with a uniform exponential dichotomy of rate $\lambda > 0$ and $M + \mathfrak{v} < \lambda$ ($\mathfrak{v} > 0$) is vacuous because $P(0) + Q(0) = I \ne 0$ forces $\lambda \le M$ (`not_exists_uniformExpDichotomy_lt_rate`). Introducing an exponential decay factor $e^{-\varepsilon s}$ ($\varepsilon \ge 0$) in the perturbation relaxes the threshold to $M + v_0 < \lambda + \varepsilon_1$ and yields the non-vacuous theorem `isContDiffTopologicallyEquivalentOn_one_of_expDichotomy`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2107_06745.lean`](Papers/arxiv_2107_06745/) | Umbrella module re-exporting all submodules |
| [`Preliminaries.lean`](Papers/arxiv_2107_06745/Preliminaries.lean) | Continuous $L^1$ Grönwall inequalities, linear transition operator $X(t, s)$, Green's operator $\mathcal{G}(t, s)$, and standing conditions **(c1)**–**(c5)** (Section 2) |
| [`QuasilinearFlow.lean`](Papers/arxiv_2107_06745/QuasilinearFlow.lean) | Global existence, uniqueness, cocycle property, Grönwall Lipschitz bounds, and spatial $C^r$ smoothness of the quasilinear flow $y(t, \tau, \eta)$ |
| [`QuasilinearVariational.lean`](Papers/arxiv_2107_06745/QuasilinearVariational.lean) | First- and second-order variational differential equations for $\partial_\eta y(t, \tau, \eta)$ and $\partial_\eta^2 y(t, \tau, \eta)$ |
| [`QuasilinearIntegral.lean`](Papers/arxiv_2107_06745/QuasilinearIntegral.lean) | $(c4)$-free global flow API, Duhamel variation-of-constants formulas, and improper Green-integral properties |
| [`TopologicalEquivalence.lean`](Papers/arxiv_2107_06745/TopologicalEquivalence.lean) | Definition 3.1 of $J$-topological equivalence, auxiliary fixed-point maps, conjugacies $H$ and $G$, and Theorem 3.2 |
| [`FirstOrderSmoothnessBase.lean`](Papers/arxiv_2107_06745/FirstOrderSmoothnessBase.lean) | Definition 4.1 of $C^r$-topological equivalence, Lemma 4.2, Corollary 4.3, and variational injectivity of $\partial_\eta G(\tau, \eta)$ |
| [`FirstOrderSmoothness.lean`](Papers/arxiv_2107_06745/FirstOrderSmoothness.lean) | Theorem 4.4, Corollary 4.5 (vacuity witness and exponential-decay repair), and Corollary 4.6 (counterexample and amended theorems) |
| [`SecondOrderSmoothnessBase.lean`](Papers/arxiv_2107_06745/SecondOrderSmoothnessBase.lean) | Lemma 5.1, Corollary 5.2, Theorem 5.3, Lemma 5.4, Corollary 5.5, and Lemma 5.6 |
| [`SecondOrderSmoothness.lean`](Papers/arxiv_2107_06745/SecondOrderSmoothness.lean) | Corollary 5.7 (non-resonant and resonant cases), Theorem 5.8 (counterexample and amended theorems), and Remark 5.9 |

## Main Results

All public declarations reside in `namespace Papers.arxiv_2107_06745`:

- **Theorem 3.2**: `isTopologicallyEquivalentOn_Ici_zero` (and `(c1)`-free Green-integral variant `isTopologicallyEquivalentOn_Ici_zero_of_bounded`) — under **(c1)**–**(c3)**, $\dot{x} = A(t)x$ and $\dot{y} = A(t)y + f(t, y)$ are topologically equivalent on $[0, \infty)$ via $H(t, \xi) = \xi + w^*(t; (t, \xi))$ and $G(t, \eta) = \eta + z^*(t; (t, \eta))$.
- **Theorem 4.4**: `isContDiffTopologicallyEquivalentOn_one` — under **(c1)**–**(c5)** with $r = 1$ in **(c4)**, $H(\tau, \cdot)$ and $G(\tau, \cdot)$ are global $C^1$ diffeomorphisms of $\mathbb{R}^d$ for every $\tau \ge 0$, establishing $C^1$-topological equivalence on $[0, \infty)$.
- **Corollary 4.5 (repaired)**: `isContDiffTopologicallyEquivalentOn_one_of_expDichotomy` — $C^1$-topological equivalence under a uniform exponential dichotomy with exponentially decaying perturbation bounds $u(s) = u_0 e^{-\varepsilon_0 s}$, $v(s) = v_0 e^{-\varepsilon_1 s}$, $2 K_0 v_0 < \lambda$, and $M + v_0 < \lambda + \varepsilon_1$.
- **Corollary 4.6 (repaired)**: `isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy` and `exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy` — $C^1$-topological equivalence under a nonuniform exponential dichotomy ($K(s) = C e^{\varepsilon_1 s}$, $h(s) = e^{-\lambda s}$) when $\varepsilon_1 \le \varepsilon_0$, $M < \lambda$, and $2 C \nu < \lambda$.
- **Theorem 5.3**: `isContDiffTopologicallyEquivalentOn_two` — under **(c1)**–**(c5)** with $r = 2$ in **(c4)** and the second-order variational integrability condition Eq. (5.3), the systems are $C^2$-topologically equivalent on $[0, \infty)$.
- **Theorem 5.8 (repaired) & Remark 5.9**: `isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy`, `exists_isContDiffEquiv_two_of_nonuniformExpDichotomy`, and `exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps` — $C^2$-topological equivalence under a nonuniform exponential dichotomy when $\varepsilon_1 \le \varepsilon_0$, $M < \lambda$, $3 M < \lambda + \varepsilon_2$, and $2 M < \lambda + \varepsilon_2 - \varepsilon_1$ (reducing to $2 M < \lambda$ and $3 M < \lambda + \varepsilon$ when $\varepsilon_0 = \varepsilon_1 = \varepsilon_2 = \varepsilon$).
