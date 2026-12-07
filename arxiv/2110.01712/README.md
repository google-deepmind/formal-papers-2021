# Feedback Control of Social Distancing for COVID-19 via Elementary Formulae

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Michel Fliess, Cédric Join, and
Alberto d'Onofrio, *Feedback control of social distancing for COVID-19 via elementary formulae*
(`arXiv:2110.01712v2`, IFAC PapersOnLine, 2022).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Michel Fliess, Cédric Join, and Alberto d'Onofrio, *Feedback control of social distancing for
COVID-19 via elementary formulae* (`arXiv:2110.01712v2`, compiled source
`CovidMATHMOD22_arXiv.tex`). Each item below is accompanied by a
compiling counterexample and a amended theorem in `Papers/arxiv_2110_01712/`.

### 1. Sign Reversal in the Time-Varying Recovery Rate Identity `\eqref{bb}`

- **Compiled location**: `CovidMATHMOD22_arXiv.tex`, Section 2.4,
  Remark 2 (``, line 199).
- **Compiled statement**:
  $$\gamma = \frac{\dot{I} - \beta I S}{I}.$$
- **Note**: In the paper's SIR differential equations `\eqref{SIR}` (lines 136–138),
  $$\dot{I} = \beta I S - \gamma I.$$
  Solving for $\gamma$ when $I \neq 0$ gives
  $$\gamma = \frac{\beta I S - \dot{I}}{I} = \beta S - \frac{\dot{I}}{I},$$
  matching the constant-$\gamma$ identity displayed earlier on line 194. The numerator in
  `\eqref{bb}` reverses the sign of $\gamma$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2110_01712.erratum_bb_counterexample` (`Papers/arxiv_2110_01712/Models.lean`)
    constructs the global normalized SIR trajectory $\gamma(t) \equiv 1$,
    $I(t) = \frac{1}{4} e^{-t/2}$, $R(t) = \frac{1}{2}(1 - e^{-t/2})$,
    $S(t) = \frac{1}{2} + \frac{1}{4} e^{-t/2}$, and $\beta(t) = \frac{1}{2 S(t)}$, which satisfies
    $S + I + R = 1$ and $S(t), I(t), \beta(t), \gamma(t) > 0$, $R(t) \ge 0$ for all $t \ge 0$, yet
    $(\dot{I}(0) - \beta(0) I(0) S(0)) / I(0) = -1 \neq 1 = \gamma(0)$.
  - `Papers.arxiv_2110_01712.sir_timeVarying_gamma_identifiable` establishes the repaired
    identity $\gamma(t) = (\beta(t) I(t) S(t) - \dot{I}(t)) / I(t)$.

### 2. Unshifted `[0, τ]` Polynomial Weights in the Sliding-Window Estimator `F_est`

- **Compiled location**: `CovidMATHMOD22_arXiv.tex`, Section 4.1,
  line 257.
- **Compiled statement**:
  $$F_{\mathrm{est}}(t) = -\frac{6}{\tau^3} \int_{t-\tau}^{t}
    \left((t - 2\sigma)\Delta I(\sigma) + \mathfrak{a}\sigma(\tau - \sigma)\Delta\beta(\sigma)\right)
    d\sigma.$$
- **Note**: Integrating by parts twice on the sliding window $[t - \tau, t]$ with boundary
  annihilator $(\sigma - t + \tau)(t - \sigma)$ yields the shifted weights
  $(2t - \tau - 2\sigma)$ and $(\sigma - t + \tau)(t - \sigma)$. The compiled integrand writes the
  unshifted $[0, \tau]$ weights $(t - 2\sigma)$ and $\sigma(\tau - \sigma)$, which coincide with the
  sliding-window estimator at $t = \tau$ (`fEstPaper_eq_mfcAlgebraicEst_at_window`) but fail to
  annihilate initial conditions or recover constant disturbances $F \equiv \Phi$ when $t \neq \tau$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2110_01712.erratum_fEstPaper_counterexample`
    (`Papers/arxiv_2110_01712/ModelFreeControl.lean`) exhibits the ultra-local solution
    $\frac{d}{dt}\Delta I = 1 + 1 \cdot \Delta\beta$ with $\mathfrak{a} = 1$, $\tau = 1$,
    $\Delta I(\sigma) = \sigma$, and $\Delta\beta(\sigma) = 0$ (constant disturbance $F \equiv 1$),
    for which `fEstPaper` at $t = 2$ evaluates to $10 \neq 1$, whereas the shifted sliding-window
    estimator `Dynamics.mfcAlgebraicEst` recovers $1$.

### 3. Sign Reversal in the Algebraic Recovery Rate Estimator `\eqref{estim}`

- **Compiled location**: `CovidMATHMOD22_arXiv.tex`, Section 5,
  `\eqref{estim}` (line 277).
- **Compiled statement**:
  $$\gamma_{\mathrm{est}} = \frac{[\dot{I}]_{\mathrm{est}} - \beta I S}{I}.$$
- **Note**: This formula propagates the sign reversal from `\eqref{bb}` (Item 1 above).
- **Counterexample and formalization**:
  - `Papers.arxiv_2110_01712.erratum_estim_counterexample`
    (`Papers/arxiv_2110_01712/ModelFreeControl.lean`) instantiates `gammaEstPaper` on the
    normalized interior SIR solution from Item 1 with exact derivative estimate
    $[\dot{I}]_{\mathrm{est}} = \dot{I}$, proving $\gamma_{\mathrm{est}}(0) \neq \gamma(0)$ while
    `gammaEstRepaired` equals $\gamma(0)$.
  - `Papers.arxiv_2110_01712.gammaEstRepaired`
    (`Papers/arxiv_2110_01712/ModelFreeControl.lean`) defines
    $\gamma_{\mathrm{est,repaired}} = (\beta I S - [\dot{I}]_{\mathrm{est}}) / I$, and
    `gammaEstRepaired_exact` / `gammaEstRepaired_error_bound` establish exact recovery when
    $[\dot{I}]_{\mathrm{est}} = \dot{I}$ and the exact sensitivity bound
    $\lvert \gamma_{\mathrm{est,repaired}}(t) - \gamma(t) \rvert = \lvert [\dot{I}]_{\mathrm{est}}(t) - \dot{I}(t) \rvert / I(t)$.

## Source & Attribution

- **Title**: Feedback control of social distancing for COVID-19 via elementary formulae
- **Authors**: Michel Fliess, Cédric Join, Alberto d'Onofrio
- **Copyright**: Copyright © 2021 the author(s), retained under the license below.
- **Source**: https://arxiv.org/abs/2110.01712 (`arXiv:2110.01712v2`; published in *IFAC
  PapersOnLine*, 2022, DOI: https://doi.org/10.1016/j.ifacol.2022.09.134)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY
  4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2110_01712.lean`
  and `Papers/arxiv_2110_01712/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated adaptation translating and formalizing the mathematical definitions,
  statements, and proofs of the preprint in Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized theorems are verified in Lean 4 (`v4.36.0`) with zero `sorry`s under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: Every analytical model, differential flatness equivalence, open-loop trajectory
  formula, asymptotic steady-state limit, acceptable long-run distancing rate calculation,
  ultra-local tracking error decomposition, intelligent proportional (`iP`) closed-loop stability
  and ISS/CICS analysis, sliding-window algebraic remainder estimator, and algebraic recovery rate
  estimator from Sections 2–5 of `CovidMATHMOD22_arXiv.tex`.
- **Out of scope**: Numerical discretization experiments, stochastic Gaussian noise simulations,
  and simulation plots (Figures 1–3).
- **Source discrepancies**: Three sign/shift discrepancies in the compiled preprint formulas
  (`\eqref{bb}`, the sliding-window weights in `F_est`, and `\eqref{estim}`) are documented with
  explicit counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2110_01712.lean`](Papers/arxiv_2110_01712/): Top-level module exporting the full
  formalization under `namespace Papers.arxiv_2110_01712`.
- [`Papers/arxiv_2110_01712/Models.lean`](Papers/arxiv_2110_01712/Models.lean): Controlled SIR and SEIR ODE models
  (`\eqref{SIR}`, `\eqref{SEIR}`), population conservation (`\eqref{1}`, `\eqref{inv}`), forward
  and converse differential flatness (`\eqref{a}`–`\eqref{c}`, Remark 1, SEIR flatness), rational
  identifiability of constant and time-varying recovery rates `γ`, and counterexample
  `erratum_bb_counterexample` to `\eqref{bb}`.
- [`Papers/arxiv_2110_01712/FlatnessControl.lean`](Papers/arxiv_2110_01712/FlatnessControl.lean): Exponential infectious
  reference trajectory `iRef`, flatness-derived `rRef`, `sRef`, and `betaFlat`, global SIR
  feasibility (`isSIRSolution_flatnessReference`), asymptotic steady states `sInf` and `betaInf`
  (`\eqref{susc}`, `\eqref{rat}`), acceptable long-run decay exponent `lambdaAccept` (`\eqref{lambda}`),
  boundary limits as `λ → (γ I₀)⁺` and `λ → γ⁻`, and strict monotonicity `sInf_lt_sAcceptInf`.
- [`Papers/arxiv_2110_01712/ModelFreeControl.lean`](Papers/arxiv_2110_01712/ModelFreeControl.lean): Ultra-local tracking
  error decomposition (`\eqref{ul}`), intelligent proportional (`iP`) feedback controller
  (`\eqref{ip}`), closed-loop ODE, exact disturbance cancellation, exponential ISS bound, CICS
  asymptotic tracking, sliding-window algebraic remainder estimator (`fEstPaper` and
  `erratum_fEstPaper_counterexample`), and algebraic recovery rate estimator (`gammaEstPaper`,
  `gammaEstRepaired`, `gammaEstRepaired_exact`, `gammaEstRepaired_error_bound`).
- `## Formalization Notes`: Detailed formalization notes, counterexamples, and
  amended statements.
