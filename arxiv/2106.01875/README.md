# Formalization of `arXiv:2106.01875v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Riccardo Michielan and Clara Stegehuis, *Cliques in geometric inhomogeneous random graphs* (`arXiv:2106.01875v3`, DOI `10.1093/comnet/cnac002`).

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX statements in
`main.tex` (`arXiv:2106.01875v3`) and their formally verified
statements under standard Lean axioms. Every discrepancy below is both refuted in its literal form
and proved in sharp amended form in `Papers/arxiv_2106_01875/`.

### Discrepancy 1: Upper Thresholds $\varepsilon < 1/2$ and $\varepsilon w_0 < 1$ in Localized Clique Bounds

* **Source locations**: `main.tex:176-179` (``), `main.tex:194-225`
  (``), `main.tex:449-454` (``), and
  `main.tex:502-525` (`arXiv:2106.01875v3`).
* **Literal printed statement**: Section 2.1 sets $\varepsilon \in (0, 1)$, $\alpha_i \ge 0$, and
  $\beta_i^{(h)} \le 0$, and states Theorem 1(i)–(ii) and Lemma 4 for every such $\varepsilon$.
* **Note**:
  1. **(1a — torus distance bound $\varepsilon < 1/2$)**: On the unit circle
     $\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$, distances satisfy $|a - b|_C \le 1/2$. Whenever
     $\beta_i^{(h)} = 0$ for some $i > 1$ and $h$ (in particular for the non-geometric optimizer
     $\boldsymbol{\beta}^* = 0$ when $k > 2 / (3 - \tau)$) and $\varepsilon \in [1/2, 1)$, the
     constraint $|x_{v_i}^{(h)} - x_{v_1}^{(h)}|_C \in [\varepsilon, 1/\varepsilon]$ restricts to
     at most a singleton $\{1/2\}$ of Haar measure $0$, so
     $N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)}) = 0$ almost surely and
     $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})] = 0$ for all $n$.
  2. **(1b — Pareto support bound $\varepsilon w_0 < 1$)**: Pareto weights are supported on
     $[w_0, \infty)$. Whenever $\alpha_i = 0$ for some $i$ (in particular for the geometric optimizer
     $\boldsymbol{\alpha}^* = 0$ when $k < 2 / (3 - \tau)$) and $\varepsilon w_0 \ge 1$ (which
     can occur inside $(0, 1/2)$ whenever $w_0 > 2$), the constraint
     $\mathbf{w}_{v_i} \in [\varepsilon, 1/\varepsilon]$ lies in $(-\infty, w_0]$ of Pareto
     measure $0$, again forcing $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})] = 0$
     for all $n$.
* **Lean 4 counterexample and formalization**:
  * Disproofs: `Papers.arxiv_2106_01875.girgLocalizedCliqueCount_opt_ng_vanish_of_half_le_eps`,
    `Papers.arxiv_2106_01875.disproof_thm_lowerbound_of_half_le_eps` ($d = 1, k = 3, w_0 = 1,
    \tau = 21/10, \gamma = 2$, $\varepsilon \in [1/2, 1)$),
    `Papers.arxiv_2106_01875.girgLocalizedCliqueCount_opt_g_vanish_of_one_le_eps_mul_w0`, and
    `Papers.arxiv_2106_01875.disproof_thm_lowerbound_of_one_le_eps_mul_w0` ($d = 1, k = 3,
    w_0 = 4, \tau = 27/10, \gamma = 2$, $\varepsilon \in [1/4, 1/2)$) in
    `Papers/arxiv_2106_01875/Errata.lean`.
  * Amended theorems (`0 < ε`, `ε < 1/2`, `ε * w₀ < 1`):
    `Papers.arxiv_2106_01875.thm_lowerbound_expected`,
    `Papers.arxiv_2106_01875.lemma_selfaveraging`, and
    `Papers.arxiv_2106_01875.thm_lowerbound_prob` in `LowerBound.lean` and `SelfAveraging.lean`.

### Discrepancy 2: $\varepsilon$-Dependence of $c(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$ in Theorem 1(ii)

* **Source locations**: `main.tex:220-223` (``, `arXiv:2106.01875v3`).
* **Literal printed statement**: Theorem 1(ii) asserts the existence of $c(\boldsymbol{\alpha}^*,
  \boldsymbol{\beta}^*) > 0$ independent of $\varepsilon$ and $n$ such that
  $\lim_{n \to \infty} \mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) /
  n^{f(\alpha^*, \beta^*)} \le c) = 0$.
* **Note**: Even on the valid open interval $0 < \varepsilon < \min(1/2, 1/w_0)$, in the
  non-geometric regime $k > 2 / (3 - \tau)$ with $w_0 \le 2$, the attribute measure of
  $M_\varepsilon^{(\alpha^*, \beta^*)}$ carries a coordinate-difference factor $\le 1 - 2\varepsilon
  \to 0$ as $\varepsilon \uparrow 1/2$, bounding the rescaled expectation by $K (1 - 2\varepsilon)$.
  By Markov's inequality, for any fixed $c > 0$, choosing $\varepsilon < 1/2$ close enough to $1/2$
  forces $\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) /
  n^{f(\alpha^*, \beta^*)} \le c) \ge 1/2$ for all large $n$.
* **Lean 4 counterexample and formalization**:
  * Disproofs: `Papers.arxiv_2106_01875.disproof_thm_lowerbound_prob_eps_independent` and
    `Papers.arxiv_2106_01875.disproof_thm_lowerbound_prob_eps_independent_example` in
    `Papers/arxiv_2106_01875/Errata.lean`.
  * Amended theorems: fixed-$\varepsilon$ bound `Papers.arxiv_2106_01875.thm_lowerbound_prob`
    and uniform bound on $(0, \varepsilon_0]$ for any admissible $\varepsilon_0 < \min(1/2, 1/w_0)$
    in `Papers.arxiv_2106_01875.thm_lowerbound_prob_uniform` (`SelfAveraging.lean`).

### Discrepancy 3: Printed $w_1 w_j$ Numerator and Auxiliary Typos in $J^{\mathrm{G}}$

* **Source locations**: `main.tex:237` (``), `main.tex:547`
  (``), `main.tex:774` (`(w_1 \cdots w_k)^\tau`), and
  `main.tex:787` (`R^{\mathrm{NG}}(\varepsilon)` in the geometric proof), `arXiv:2106.01875v3`.
* **Literal printed statement**: Both `\eqref{eq:JG}` (`main.tex:237`) and Lemma 5(ii)
  (`main.tex:547`) print $w_1 w_j$ inside every pair factor $\min(1, (w_1 w_j / \|z_i - z_j\|^d)^\gamma)$
  instead of $w_i w_j$, while `main.tex:774` prints $(w_1 \cdots w_k)^\tau$ for
  $(w_1 \cdots w_k)^{-\tau}$ and `main.tex:787` prints $R^{\mathrm{NG}}(\varepsilon)$ for
  $R^{\mathrm{G}}(\varepsilon)$.
* **Note**: Because the weight integral over $w_2, \dots, w_k \in [w_0, \infty)$ acts on
  $(w_1 \cdots w_k)^{-\tau}$ while the connection factors with $w_1 w_j$ are independent of $w_i$
  ($i \ge 2$) and equal $1$ on a large $w_1$ wedge, the literal $w_1 w_j$ integrand integrates to
  $\infty$ whenever $k \ge 3$ and $\tau < 3$. Substituting the actual GIRG edge probability
  factor $w_i w_j$ from `\eqref{eq:edgeprob}` (`main.tex:140`, also printed correctly in `main.tex:770`
  and `775`) yields the convergent integral $J^{\mathrm{G}} < \infty$ whenever $1 \le k < 2 / (3 - \tau)$.
* **Lean 4 counterexample and formalization**:
  * Disproofs: `Papers.arxiv_2106_01875.girgJGTypoLintegral_eq_top` (`IntegralsG.lean`) and
    `Papers.arxiv_2106_01875.disproof_thm_totalcliques_g_w1wj_typo_diverges` (`ErrataTotal.lean`).
  * Amended definitions & finiteness proofs: `Papers.arxiv_2106_01875.girgJG` and
    `Papers.arxiv_2106_01875.lemma_integralconvergence_g` (`IntegralsG.lean`), with critical-boundary
    sharpness in `Papers.arxiv_2106_01875.girgJNGLintegral_eq_top_of_le` (`IntegralsNG.lean`) and
    `Papers.arxiv_2106_01875.girgJGLintegral_eq_top_of_ge` (`IntegralsG.lean`).

### Discrepancy 4: Pareto Density Normalization and $\mu^{k-1}$ Exponent in Theorem 2

* **Source locations**: `main.tex:246` (``), `main.tex:251`
  (``), `main.tex:709-720` (``), and
  `main.tex:774-776` (``), `arXiv:2106.01875v3`.
* **Literal printed statements**:
  1. **(4a — Non-geometric limit)**: `main.tex:246` prints
     $N(\mathcal{K}_k) / n^{(3 - \tau)k/2} \stackrel{p}{\longrightarrow}
     \frac{J^{\mathrm{NG}}}{\mu^{(\tau - 1)k/2} k!}$.
  2. **(4b — Geometric limit)**: `main.tex:251` prints
     $N(\mathcal{K}_k) / n \stackrel{p}{\longrightarrow} \frac{J^{\mathrm{G}}}{\mu^{1 - k} k!}$.
* **Note**:
  1. In `main.tex:709` and `main.tex:758`, the Pareto weight differential $dF(w_i) =
     (\tau - 1) w_0^{\tau - 1} w_i^{-\tau}\,dw_i$ (`main.tex:128`) is replaced by $w_i^{-\tau}\,dw_i$,
     omitting the normalization factor $((\tau - 1) w_0^{\tau - 1})^k$ in both regimes. Whenever
     $(\tau - 1) w_0^{\tau - 1} \ne 1$, the true non-geometric limit is
     $\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1)k/2} k!} J^{\mathrm{NG}}$, refuting
     convergence in probability to the unnormalized printed ratio.
  2. In Section 4.2 (`main.tex:768-776`), the $k - 1$ position changes of variables
     $z_i = (\mu n)^{1/d}(x_i - x_1)$ ($i = 2, \dots, k$) yield Jacobian $((\mu n)^{-1/d})^d =
     (\mu n)^{-1}$ per index, giving total factor $(\mu n)^{-(k - 1)}$ rather than $(\mu n)^{k - 1}$
     (printed in `main.tex:774`). Thus $n^k (\mu n)^{-(k - 1)} = n / \mu^{k - 1} = \mu^{1 - k} n$,
     making the true geometric limit
     $\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{k - 1} k!} J^{\mathrm{G}}$ (with $\mu^{k - 1}$ in
     the denominator, equivalently $\mu^{1 - k}$ in the numerator). Whenever
     $((\tau - 1) w_0^{\tau - 1})^k \ne \mu^{2(k - 1)}$, convergence in probability to
     $J^{\mathrm{G}} / (\mu^{1 - k} k!)$ is refuted.
  3. Note also that in Section 4.4 (`main.tex:810` and `814`), the equalities
     $\mathbb{P}(\mathbf{v} \in W^{(\star)}(\varepsilon) \mid \mathrm{GIRG}|_{\mathbf{v}} = \mathcal{K}_k)
     = J^{(\star)}(\varepsilon) / J^{(\star)}$ hold in the $n \to \infty$ limit (with common
     prefactors cancelling identically at finite $n$ in `cond_girgWNGEvent_eq` and `cond_girgWGEvent_eq`,
     yielding asymptotic convergence in `thm_typicalcliques_ng_tendsto` and
     `thm_typicalcliques_g_tendsto` and uniform lower bounds $\ge p$ across all $n$ in
     `thm_typicalcliques_ng` and `thm_typicalcliques_g`).
* **Lean 4 counterexample and formalization**:
  * Disproofs: `Papers.arxiv_2106_01875.disproof_thm_totalcliques_ng_unnormalized`,
    `Papers.arxiv_2106_01875.disproof_thm_totalcliques_ng_unnormalized_example`
    ($d = 1, w_0 = 1, \tau = 21/10, \gamma = 2, k = 3$),
    `Papers.arxiv_2106_01875.disproof_thm_totalcliques_g_printed`, and
    `Papers.arxiv_2106_01875.disproof_thm_totalcliques_g_printed_example`
    ($d = 1, w_0 = 1, \tau = 27/10, \gamma = 2, k = 3$) in `Papers/arxiv_2106_01875/ErrataTotal.lean`.
  * Repaired limits: `Papers.arxiv_2106_01875.girgNGPrefactor` (`RescaledLimitsNG.lean`),
    `Papers.arxiv_2106_01875.girgGPrefactor` (`RescaledLimitsG.lean`),
    `Papers.arxiv_2106_01875.thm_totalcliques_ng`, and
    `Papers.arxiv_2106_01875.thm_totalcliques_g` (`TotalCliques.lean`).

## Source & Attribution

- **Title**: *Cliques in geometric inhomogeneous random graph* (compiled preprint title: *Cliques in geometric inhomogeneous random graphs*)
- **Author(s)**: Riccardo Michielan, Clara Stegehuis
- **Copyright**: Copyright © 2021 Riccardo Michielan, Clara Stegehuis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01875 (`arXiv:2106.01875v3`); DOI: https://doi.org/10.1093/comnet/cnac002; Journal of Complex Networks, Volume 10, Issue 1, February 2022, cnac002.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All compiled mathematical definitions, lemmas, and theorems in `main.tex` (`arXiv:2106.01875v3`, Sections 1–4, excluding the empirical simulation plots in Figures 2a–2b of Section 2.3 and the uncompiled `\begin{comment}` section) are formalized inside `namespace Papers.arxiv_2106_01875` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Joint intended-domain non-vacuity is verified in both the non-geometric regime ($d = 1, w_0 = 1, \tau = 21/10, \gamma = 2, k = 3, \varepsilon = 1/4$) and the geometric regime ($d = 1, w_0 = 1, \tau = 27/10, \gamma = 2, k = 3, \varepsilon = 1/4$) via `girg_nonvacuity_ng_example` and `girg_nonvacuity_g_example`.

Four statement discrepancies present in the preprint have counterexamples formalized in their literal form and proved in sharp amended form (see `## Formalization Notes` for line-level details):
1. Sharp localized parameter thresholds $0 < \varepsilon < 1/2$ and $\varepsilon w_0 < 1$ in Theorem 1 and Lemma 4 (`Errata.lean`).
2. $\varepsilon$-dependence of the constant $c > 0$ in Theorem 1(ii) (`Errata.lean`, repaired per fixed $\varepsilon$ and uniformly on $(0, \varepsilon_0]$ in `SelfAveraging.lean`).
3. Correction of the printed $w_1 w_j$ typo to $w_i w_j$ in $J^{\mathrm{G}}$ (`IntegralsG.lean`, `ErrataTotal.lean`).
4. Inclusion of the Pareto density normalization factor $((\tau - 1) w_0^{\tau - 1})^k$ in Theorem 2(i)–(ii) and correction of the Jacobian exponent $\mu^{k - 1}$ in Theorem 2(ii) (`RescaledLimitsNG.lean`, `RescaledLimitsG.lean`, `TotalCliques.lean`, `ErrataTotal.lean`).

## Module Map

- `Papers/arxiv_2106_01875.lean` — Root umbrella re-exporting all 15 modules.
- `Papers/arxiv_2106_01875/Model.lean` — Pareto weight law (`paretoMeasure`), $d$-dimensional torus $\ell_\infty$ metric (`UnitAddTorus (Fin d)`), GIRG edge probabilities, and joint probability measure `girgMeasure`.
- `Papers/arxiv_2106_01875/CliqueCounts.lean` — $k$-clique events, `girgCliqueCount`, attribute exchangeability, exact first-moment formula, and overlapping-pair variance bound.
- `Papers/arxiv_2106_01875/Defs.lean` — Localized sets $M_\varepsilon^{(\alpha, \beta)}$, scaling exponent $f(\alpha, \beta)$, optimizers $(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$, typical sets $W^{\mathrm{NG}}(\varepsilon)$ / $W^{\mathrm{G}}(\varepsilon)$, convergence in probability, and probabilistic Landau symbols.
- `Papers/arxiv_2106_01875/Optimization.lean` — Phase-transition threshold $\tau_k = 3 - 2/k$ (Figure 1), global upper bound, and strict uniqueness of $(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$ off the critical curve.
- `Papers/arxiv_2106_01875/LowerBound.lean` — Section 3.1 localized expected clique lower bound (Theorem 1(i)).
- `Papers/arxiv_2106_01875/SelfAveraging.lean` — Variance decay for $W^{\mathrm{NG}}(\varepsilon)$ and $W^{\mathrm{G}}(\varepsilon)$, Lemma 4 (`lemma_selfaveraging`), Chebyshev relative concentration, and Theorem 1(ii) (`thm_lowerbound_prob`, `thm_lowerbound_prob_uniform`).
- `Papers/arxiv_2106_01875/Errata.lean` — Counterexamples and disproofs for Section 3 (Discrepancies 1a, 1b, 2).
- `Papers/arxiv_2106_01875/IntegralsNG.lean` — Non-geometric limit integral $J^{\mathrm{NG}}$, Lemma 5(i) (`lemma_integralconvergence_ng`), positivity, monotone truncation limit, and threshold sharpness.
- `Papers/arxiv_2106_01875/IntegralsG.lean` — Geometric limit integral $J^{\mathrm{G}}$, Lemma 5(ii) (`lemma_integralconvergence_g`), positivity, monotone truncation limit, threshold sharpness, and $w_1 w_j$ divergence proof.
- `Papers/arxiv_2106_01875/RescaledLimitsNG.lean` — Normalized non-geometric prefactor `girgNGPrefactor` and rescaled first-moment convergence in Section 4.1.
- `Papers/arxiv_2106_01875/TorusWraparound.lean` — Torus inner/outer slice decomposition and large-weight outer tail bound (`lintegral_outer_large_le`).
- `Papers/arxiv_2106_01875/GeometricTail.lean` — Small-weight outer bound and vanishing of the rescaled torus outer tail (`tendsto_girgTorusOuter_tail`).
- `Papers/arxiv_2106_01875/RescaledLimitsG.lean` — Normalized geometric prefactor `girgGPrefactor` and rescaled first-moment convergence in Section 4.2.
- `Papers/arxiv_2106_01875/TotalCliques.lean` — Theorem 2 (`thm_totalcliques_ng`, `thm_totalcliques_g`, $\Theta_{\mathbb{P}}$ forms), Section 4.3 moment-based optimality (`girgExponent_le_max_via_moments`), and Theorem 3 (`thm_typicalcliques_ng`, `thm_typicalcliques_g`).
- `Papers/arxiv_2106_01875/ErrataTotal.lean` — Disproofs of the unnormalized/sign-inverted printed limits in Theorem 2 and joint non-vacuity witnesses (`girg_nonvacuity_ng_example`, `girg_nonvacuity_g_example`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_01875'
lake exe axioms --module 'Papers.arxiv_2106_01875'
```
