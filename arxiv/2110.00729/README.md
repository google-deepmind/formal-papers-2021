# `arxiv-2110.00729`: Nonexistence of Global Positive Solutions for $p$-Laplacian Equations with Non-Linear Memory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Cauchy problem in $\mathbb{R}^d$ ($d \ge 1$) for the $p$-Laplacian
evolution equation with nonlinear Riemann–Liouville memory source
$$u_t - \operatorname{div}(|\nabla u|^{p-2} \nabla u) = \int_0^t (t - s)^{-\gamma} u(s, x)^q \, \mathrm{d}s, \qquad u \ge 0, \qquad u(0, x) = u_0(x),$$
and its extension to general Carathéodory fluxes $A(t, x, u, \nabla u)$. All results in this
formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axiomatizations.

## Formalization Notes

- **Remark 1.2 (bullet 2)**: Where the preprint informally writes $q_c = p_c$ for $p = 2$,
  equation (1.5) defines $p_c = \max\{1/\gamma, q_c\}$. The formalization separates the scaling
  branch `nonlocalHeatScalingBranch` ($= q_c(d, 2, \gamma)$) from `nonlocalHeatExponent`
  ($= p_c$), and proves that the full maximum $\max\{(p - 1)/\gamma, q_c\}$ matches $p_c$.
- **Proposition 2.4 (`\label{IP}`)**: Formalized on $(c, d)$ under the Hardy–Littlewood–Sobolev
  integrability condition $1/p + 1/q \le 1 + \alpha$ ($p, q > 1$), matching the statement domain
  $(c, d)$ rather than the minor $(0, T)$ typo in `main.tex`.
- **Proposition 2.6 & Lemma 2.7**: Left Abel inversion and
  $-D(D_{d^-}^\alpha \varphi) = D_{d^-}^{1+\alpha}\varphi$ are stated almost everywhere on
  $(c, d)$ with explicit `DifferentiableAt` guards; Lemma 2.7 replaces the informal $\sigma \gg 1$
  with the sharp thresholds $\alpha < \sigma$ and $1 + \alpha < \sigma$.
- **Definition 3.1 (`weakLifespan`)**: Defined directly on solution pairs `(u₀, u)` without
  assuming unproved uniqueness.
- **Critical-memory scaling (`CriticalMemory.lean`)**: The critical-memory case $q = (p - 1)/\gamma$
  is proved via a fixed-$B_0$ dyadic time-shell argument, closing the $B = R^{-\theta} T^\theta$
  scaling step in `main.tex` without altering Theorem 1.1.

## Source & Attribution

- **Title**: *Nonexistence of global positive solutions for p-Laplacian equations with non-linear memory*
- **Author(s)**: Mokhtar Kirane, Ahmad Z. Fino, Sebti Kerbal
- **Copyright**: Copyright © 2021 Mokhtar Kirane, Ahmad Z. Fino, Sebti Kerbal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00729 (`arXiv:2110.00729v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminaries, and results of `arXiv:2110.00729v1`
(`main.tex`) under standard Lean axioms:

- **Section 1 (Theorem 1.1, Remarks 1.2–1.3)**:
  - Benchmark exponents ($p_F$, $p_c$, $q^*$), critical exponent $q_c(d, p, \gamma)$, the blow-up
    regime `IsBlowUpExponent`, extended-real reformulation, and the limits $\gamma \to 1^-$
    (`tendsto_criticalExponentQc_two`, `tendsto_criticalExponentQc_nhdsWithin_one`,
    `tendsto_max_criticalExponentQc_nhdsWithin_one`). (Historical background citations in the
    introduction are not separately restated as theorems beyond these exponent comparisons.)
  - Global nonexistence for the $p$-Laplacian problem (Theorem 1.1,
    `no_nontrivial_global_weakSolution`) and general Carathéodory operators satisfying the
    power-coercivity condition (1.10) (`no_nontrivial_global_caratheodoryWeakSolution`) or the
    coercivity/growth condition (1.9) (`no_nontrivial_global_caratheodoryWeakSolution_of_coerciveBounded`).
    Note: the $L^2_{\mathrm{loc}}(\mathbb{R}^d)$ regularity of $u_0$ is inferred automatically from
    $u \in C([0, T], L^2_{\mathrm{loc}}(\mathbb{R}^d))$ and $u(0, \cdot) = u_0$ a.e.
    (`IsCaratheodoryWeakSolutionOn.memLpLoc_init`).
- **Section 2 (Definitions 2.1–2.3, Propositions 2.4 & 2.6, Remark 2.5, Lemma 2.7)**:
  - $AC^2[c, d]$ (`IsAC2On`), Riemann–Liouville left/right fractional integrals and derivatives,
    fractional integration by parts (`fractional_integration_by_parts` under Hardy–Littlewood–Sobolev
    integrability and `fractional_integration_by_parts_of_continuousOn` for $C([c, d])$), left/right
    Abel inversion, $-D(D_{d^-}^\alpha \varphi) = D_{d^-}^{1+\alpha}\varphi$ on $AC^2[c, d]$, and
    explicit formulas for $w_1(t) = (1 - t / T)_+^\sigma$.
- **Section 3 (Definition 3.1, weak lifespan, local existence vs. blow-up)**:
  - Bochner/Sobolev space-time formulation (`IsCaratheodoryWeakSolutionOn`, `IsWeakSolutionOn`),
    finite weak lifespan (`weakLifespan_lt_top_of_nontrivial`, defined directly on solution pairs
    `(u₀, u)` without assuming uniqueness), local existence of strictly positive weak solutions
    with finite lifespan (`exists_positive_local_weakSolution`,
    `exists_local_weakSolution_not_global`), shifted nonlinear multipliers $(u + \varepsilon)^\alpha \varphi$,
    critical-memory dyadic shell test functions, subcritical/critical-$q_c$ capacity estimates with
    exact $\alpha$-cancellation, and concrete non-vacuity instantiations.

## Module Map

- `Papers/arxiv_2110_00729/Preliminaries.lean` — Critical exponents, scaling algebra, and Section 2
  fractional calculus.
- `Papers/arxiv_2110_00729/WeakSolution.lean` — Space-time domains, flux classes, weak derivatives,
  weak solution definitions, and weak lifespan.
- `Papers/arxiv_2110_00729/WeakIntegrability.lean` — Support vanishing, integrability of weak
  formulation terms, and time restriction.
- `Papers/arxiv_2110_00729/TestCutoffs.lean` — Smooth spatial radial cutoffs, fractional test
  functions, admissibility, and $(B, T)$ capacity scaling bounds.
- `Papers/arxiv_2110_00729/LocalExistence.lean` — Volterra fixed-point construction of strictly
  positive local weak solutions.
- `Papers/arxiv_2110_00729/SliceCalculus.lean` — Shifted nonlinear multiplier admissibility and
  temporal slice $W^{1,2}(0, T)$ regularity.
- `Papers/arxiv_2110_00729/TimeIntegrationByParts.lean` — Growth bound from power coercivity,
  initial trace representatives, temporal IBP, and space-time fractional IBP.
- `Papers/arxiv_2110_00729/CriticalMemoryShell.lean` — Small-$\theta$ subcritical scaling algebra
  and dyadic temporal shell cutoffs.
- `Papers/arxiv_2110_00729/SpatialCapacityDensity.lean` — Weighted Young inequality, spatial
  gradient-capacity density bounds, and $\varepsilon \to 0^+$ convergence.
- `Papers/arxiv_2110_00729/ShiftedFluxEstimates.lean` — Fixed-$\varepsilon$ coercivity and
  $\varepsilon \to 0^+$ shifted-flux bounds.
- `Papers/arxiv_2110_00729/AprioriEstimates.lean` — Linear weak inequality (`estiA`) and temporal
  absorption (`conditionI1`).
- `Papers/arxiv_2110_00729/CapacityEstimates.lean` — Unified Section 3 capacity bounds with
  $\alpha$-cancellation.
- `Papers/arxiv_2110_00729/CriticalMemory.lean` — Critical-memory global nonexistence for
  $q = (p - 1) / \gamma$.
- `Papers/arxiv_2110_00729/SubcriticalNonexistence.lean` — Subcritical, super-dimensional, and
  critical-$q_c$ global nonexistence.
- `Papers/arxiv_2110_00729/MainResults.lean` — Theorem 1.1, Remark 1.3, finite lifespan, local vs.
  global separation, and non-vacuity checks.
