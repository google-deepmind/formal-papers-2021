# On the Quasi-Steady-State Approximation in an Open Michaelis--Menten Reaction Mechanism

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Justin Eilertsen, Marc R. Roussel, Santiago Schnell, and Sebastian Walcher,
*"On the quasi-steady-state approximation in an open Michaelis--Menten reaction mechanism"*,
`arXiv:2101.05532v1` (`openMM1.tex`; published in
*AIMS Mathematics* **6** (2021), no. 7, 6781–6814).

## Source & Attribution

- **Title**: *On the quasi-steady-state approximation in an open Michaelis--Menten reaction mechanism*
- **Author(s)**: Justin Eilertsen, Marc R. Roussel, Santiago Schnell, Sebastian Walcher
- **Copyright**: Copyright © 2021 Justin Eilertsen, Marc R. Roussel, Santiago Schnell, Sebastian Walcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05532 (`arXiv:2101.05532v1`); DOI: https://doi.org/10.3934/math.2021398; AIMS Math. 6 (2021), no. 7, 6781-6814
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2101_05532` and all theorems
  are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
  custom axioms or external axiomatized theorems.
- Every formalizable mathematical definition, lemma, proposition, and remark in Sections 2–6 and
  Appendices A–B of `arXiv:2101.05532v1` (`openMM1.tex`) is formalized, built on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ODE.MassActionNetwork`,
  `ODE.michaelisMentenNetwork`, `Dynamics.HasFastSpectralGap`, `MvPolynomial.poincareChartU1`,
  `MvPolynomial.poincareChartU2`, and ODE stability/comparison/Bendixson APIs).
- Section 1 (introductory historical overview) and Section 7 (discussion prose) contain no formal
  theorems; Figure 1–3 parameter sets and phase-portrait trajectories are formalized mathematically
  via `exSubcritical`, `exSupercritical`, and global trajectory theorems.
- Four minor statement discrepancies identified in the source preprint are recorded with formal
  counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

Root aggregator: [`Papers/arxiv_2101_05532.lean`](Papers/arxiv_2101_05532/)

| Module | Mathematical Content & Source Sections |
| :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2101_05532/Basic.lean) | `ReactionRates`, 4-species `openMMNetwork`, conservation laws, planar ODE `\eqref{mmo}`, nullclines, invariant wedge/strip, and Figure 1 benchmarks `exSubcritical`/`exSupercritical` (§2, §3.1, §4.2–4.3) |
| [`Qualitative.lean`](Papers/arxiv_2101_05532/Qualitative.lean) | Stationary-set classification, node/saddle linearization ``(a)–(b), global first-quadrant invariance, and repaired strip-entry theorem ``(c) (§3.1) |
| [`ClosedOrbits.lean`](Papers/arxiv_2101_05532/ClosedOrbits.lean) | Bendixson and Dulac exclusion of nonconstant closed and periodic trajectories on $W$, $\mathbb{R}_{\ge 0}^2$, and $\mathbb{R}^2$, covering ``(d) (§3.1) |
| [`TFPV.lean`](Papers/arxiv_2101_05532/TFPV.lean) | Slow-manifold projection $\Pi^M$, Stoleriu ray analysis (``, ``), and the three TFPV reductions $(k_0,e_T)$, $(k_0,k_1)$, $(k_0,k_2)$ (§3.2–3.3, Appendix A) |
| [`QSS.lean`](Papers/arxiv_2101_05532/QSS.lean) | Lie-derivative classification of QSS parameters (``), ``, invariant wedge ``, and global Grönwall estimate `` (§4.2–4.4) |
| [`Invariance.lean`](Papers/arxiv_2101_05532/Invariance.lean) | Fraser invariance equation `\eqref{eq:invar}`, $\mathcal{C}_2(s)$ small-parameter expansions `\eqref{eq:expank0eT}` (§5.2), `\eqref{eq:expank0k2}` (§5.3), $(k_0, k_1)$ linear-regime expansion (§5.4), and $\delta_m$ vs. $\delta(0)$ error-bound threshold near $\alpha \approx 0.0767$ (§5) |
| [`PoincareCharts.lean`](Papers/arxiv_2101_05532/PoincareCharts.lean) | Poincaré sphere compactification, central/chart maps, orbital conjugacies, equator equilibria $\pm P_1, \pm P_2, \pm P_3$, and corrected chart-$U_2$ field `\eqref{mmopt2}` (§6, Appendix B) |
| [`ChartStability.lean`](Papers/arxiv_2101_05532/ChartStability.lean) | Walcher cubic-quadratic normal form `\eqref{nfim2d}`–`\eqref{nfim1d}` and variable-speed Lyapunov chart-transfer stability engines (Appendix B) |
| [`ChartInstability.lean`](Papers/arxiv_2101_05532/ChartInstability.lean) | Chart Chetaev instability engines, damped-quotient / backward-cone tangency theorems, and time-reversal antipodal bridges (Appendix B) |
| [`ChartU1NormalForm.lean`](Papers/arxiv_2101_05532/ChartU1NormalForm.lean) | Chart-$U_1$ equatorial zeros, cubic center-manifold rectification `u1W3`, Lyapunov/Chetaev estimates, and explicit equatorial stable manifold solution (Appendix B, ``) |
| [`ChartU1Equilibria.lean`](Papers/arxiv_2101_05532/ChartU1Equilibria.lean) | Subcritical saddle / supercritical attracting node classification of $P_1$, center-manifold tangency, and repelling node classification of $P_3$ (Appendix B, ``) |
| [`EquatorEquilibria.lean`](Papers/arxiv_2101_05532/EquatorEquilibria.lean) | Chart-$U_2$ saddle-node classification of $P_2$ (``), summary ``, and critical $k_2 e_T = k_0$ quartic normal form and `exCritical` saddle-node witness (§6, Appendix B) |
| [`SubcriticalLyapunov.lean`](Papers/arxiv_2101_05532/SubcriticalLyapunov.lean) | Inverse time-reparametrization utilities and subcritical Horn–Jackson / Bregman Lyapunov dissipation inequality for $k_0 < k_2 e_T$ (§6, ``) |
| [`SubcriticalGlobal.lean`](Papers/arxiv_2101_05532/SubcriticalGlobal.lean) | Local and global asymptotic stability of $P_0 = (\widehat{s}, \widehat{c})$ on `firstQuadrant` and on the open first-quadrant octant of `poincareSphere` (§6, ``) |
| [`SubcriticalAntifunnel.lean`](Papers/arxiv_2101_05532/SubcriticalAntifunnel.lean) | `rightAntifunnel` asymptotics and backward Ważewski shooting existence of a distinguished orbit $P_1 \to P_0$ (§4.3, §6, ``) |
| [`SubcriticalBarrier.lean`](Papers/arxiv_2101_05532/SubcriticalBarrier.lean) | Chart-$U_1$ quadratic-cubic barrier trapping any orbit emanating from $P_1$ inside `rightAntifunnel` with $c(t) \to e_T$ (§6, ``) |
| [`SubcriticalPortrait.lean`](Papers/arxiv_2101_05532/SubcriticalPortrait.lean) | Contraction along `rightAntifunnel` establishing uniqueness (up to time shift) of the distinguished trajectory $P_1 \to P_0$ on `poincareSphere` and $\mathbb{R}^2$ (§6, ``) |
| [`SupercriticalConvergence.lean`](Papers/arxiv_2101_05532/SupercriticalConvergence.lean) | Global first-quadrant and upper-hemisphere convergence to $P_1$ with $c(t) \to e_T$ in both supercritical ($k_2 e_T < k_0$) and critical ($k_2 e_T = k_0$) regimes (§6, ``, Appendix B) |
| [`SupercriticalTraps.lean`](Papers/arxiv_2101_05532/SupercriticalTraps.lean) | Southeast and Northwest trapping boxes around the supercritical saddle $P_0$, yielding branches to $P_1$ and $-P_3$ (§6, ``) |
| [`SupercriticalPortrait.lean`](Papers/arxiv_2101_05532/SupercriticalPortrait.lean) | Existence and uniqueness up to time shift of the supercritical $P_0 \to P_1$ orbit and global Poincaré sphere portrait (`` and §6 Remark) |
| [`SupercriticalFlow.lean`](Papers/arxiv_2101_05532/SupercriticalFlow.lean) | Open upper hemisphere, continuous global flow `sphereSol`, supercritical convergence on $\{c \le e_T\}$, and Barbalat criterion on compact orbits (§6 Remark) |
| [`SupercriticalBasins.lean`](Papers/arxiv_2101_05532/SupercriticalBasins.lean) | Upper-hemisphere $\omega$-limit trichotomy (`basinP1`, `stableManifoldP0`, `basinNegP3`), basin openness, and separation by $W^s(P_0)$ (§6 Remark) |
| [`SupercriticalStableManifold.lean`](Papers/arxiv_2101_05532/SupercriticalStableManifold.lean) | Construction, uniqueness, and backward $\alpha$-limit classification of the two branches $\gamma_{\mathrm{ne}}$ and $\gamma_{\mathrm{sw}}$ of $W^s(P_0)$ (§6 Remark) |
| [`SupercriticalSubregions.lean`](Papers/arxiv_2101_05532/SupercriticalSubregions.lean) | Subregions `basinP1Upper` and `basinP1Lower`, partition of `basinP1` by $\gamma_0$, and $\{P_2\}$ $\alpha$-limit with $c(t) \to +\infty$ on `basinP1Upper` (§6 Remark) |
| [`SupercriticalAlphaLimits.lean`](Papers/arxiv_2101_05532/SupercriticalAlphaLimits.lean) | Backward $\omega$-limit classification showing $\alpha(X) \subseteq \{-P_1, -P_2, P_3\}$ for every $X \in \mathrm{basinP1Lower}$ (§6 Remark) |
| [`SupercriticalAlphaWitnesses.lean`](Papers/arxiv_2101_05532/SupercriticalAlphaWitnesses.lean) | Explicit witnesses in `basinP1Lower` realizing both $\{P_3\}$ and $\{-P_1\}$ as backward $\omega$-limit sets (§6 Remark) |
| [`SupercriticalJordanCurve.lean`](Papers/arxiv_2101_05532/SupercriticalJordanCurve.lean) | Poincaré-disk projection `projDisk` and Jordan curve formed by the northeast equator arc, $\gamma_{\mathrm{ne}}$, and $\gamma_0$ bounding `basinP1Upper` (§6 Remark) |
| [`SupercriticalSubregionSeparation.lean`](Papers/arxiv_2101_05532/SupercriticalSubregionSeparation.lean) | Openness of `basinP1Upper`/`basinP1Lower`, topological separation of `basinP1` by $\gamma_0$, and complete §6 Remark theorem `supercritical_basinP1_subregions` |

## Verification

Build the full formalization with:

```bash
lake build
```

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`openMM1.tex` (`arXiv:2101.05532v1`,
Eilertsen, Roussel, Schnell, and Walcher, *On the quasi-steady-state approximation in an open
Michaelis--Menten reaction mechanism*), together with formal counterexample witnesses and the
repaired statements formalized in Lean 4 under standard Lean axioms.

### 1. Lemma 3.1(c) (``, line 282): Missing $e_T > 0$ Hypothesis for Strip Entry

- **Printed claim**: *"When $k_{-1} + k_2 > 0$ then every solution that starts in the first quadrant
  enters the (positively invariant) subset defined by $c \le e_T$ at some positive time."*
- **Discrepancy**: In the proof sketch (line 288), the bound $\dot{c} \le -(k_{-1} + k_2) e_T$ for
  $c \ge e_T$ produces a strict negative drift only when $e_T > 0$. If $e_T = 0$, then
  $\dot{c} = -(k_1 s + k_{-1} + k_2) c$, so $c(t) = 0$ is invariant and any trajectory starting at
  $c(0) > 0$ remains strictly positive ($c(t) > 0 = e_T$) for all $t \ge 0$, never entering
  $\{c \le e_T\}$.
- **Formal counterexample**: In [`Qualitative.lean`](Papers/arxiv_2101_05532/Qualitative.lean),
  `ReactionRates.pos_snd_of_eT_zero` and `ReactionRates.strip_entry_fails_when_eT_zero` prove for
  $r = (k_0, e_T, k_1, k_2, k_{-1}) = (1, 0, 1, 1, 1)$ (where $k_0, k_1, k_2, k_{-1} > 0$ and
  $k_{-1} + k_2 = 2 > 0$) and initial condition $(0, 1) \in \mathbb{R}_{\ge 0}^2$ that the unique
  global forward trajectory satisfies $x(t) \notin r.\mathrm{invariantStrip}$ for all $t \ge 0$.
- **Repaired formalization**: `ReactionRates.exists_time_mem_invariantStrip` in
  [`Qualitative.lean`](Papers/arxiv_2101_05532/Qualitative.lean) adds the hypothesis `0 < r.eT` alongside `r.IsNonneg` and
  `0 < r.km1 + r.k2`.

### 2. Section 4.2 (line 418): Leading Sign Typo in $L[\psi(s, c)]$

- **Printed claim**:
  $$
    L[\psi(s, c)] = -k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c) - (k_1 s + k_{-1} + k_2)\psi(s, c).
  $$
- **Discrepancy**: Direct differentiation gives $+k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c)$ for
  the first term rather than $-k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c)$. On $\psi(s, c) = 0$ the
  overall sign cancels, so `\eqref{LieF}` (line 422) and the resulting QSS classification stand
  unaffected.
- **Formal counterexample**: In [`QSS.lean`](Papers/arxiv_2101_05532/QSS.lean), `ReactionRates.printedLieDerivQSSPoly_ne_actual`
  proves that `r.lieDerivQSSPoly s c - r.printedLieDerivQSSPoly s c = 2 * r.k1 * (r.eT - c) *
  (-r.qssPoly s c + r.k0 - r.k2 * c)` identically, disagreeing at $(0, 0)$ whenever
  $k_1 e_T k_0 \neq 0$, and explicitly evaluating to `5 / 2` versus `-5 / 2` on `exSubcritical` at
  $(0, 0)$.
- **Exact identity**: `ReactionRates.lieDerivQSSPoly_eq` in [`QSS.lean`](Papers/arxiv_2101_05532/QSS.lean).

### 3. Appendix B (`\eqref{mmopt2}`, line 1004): Sign Typos in Chart $U_2$

- **Printed claim**: The dehomogenized chart-$U_2$ projection at $x_2 = 1$ is printed as
  $$
    \dot{x}_1 = -k_1 (x_1 + x_1^2) + k_{-1} x_3 + (k_{-1} + k_2 + k_1 e_T) x_1 x_3 +
      k_0 x_3^2 - k_1 e_T x_1^2 x_3.
  $$
- **Discrepancy**: Evaluating $-x_1 g_2 + x_2 g_1$ at $x_2 = 1$ yields $+k_1 (x_1 + x_1^2)$ and
  $+(k_{-1} + k_2 - k_1 e_T) x_1 x_3$ instead of $-k_1 (x_1 + x_1^2)$ and
  $+(k_{-1} + k_2 + k_1 e_T) x_1 x_3$ (matching the paper's subsequent linearization $\dot{y}_1 =
  k_1 y_1 + \cdots$ on line 1015 and Lemma ``).
- **Formal counterexample**: In [`PoincareCharts.lean`](Papers/arxiv_2101_05532/PoincareCharts.lean),
  `ReactionRates.mmopt2_printed_ne_actual` shows that `r.poincareU2Field x -
  r.printedPoincareU2Field x = (2 * r.k1 * (x.1 + x.1 ^ 2 - r.eT * x.1 * x.2), 0)`, disagreeing
  at $(1, 0)$ whenever $k_1 \neq 0$, and yielding `exSubcritical.printedPoincareU2Field (1, 0) =
  (-2, 0)` against `exSubcritical.poincareU2Field (1, 0) = (2, 0)`.
- **Exact system**: `ReactionRates.poincareU2Field` and
  `ReactionRates.poincareU2Field_eq_eval_poincareChartU2` in [`PoincareCharts.lean`](Papers/arxiv_2101_05532/PoincareCharts.lean),
  verified against `MvPolynomial.poincareChartU2 2`.

### 4. Appendix B Remark (lines 1036–1038): Saddle-Node Structure at $k_2 e_T = k_0$

- **Printed claim**: In the critical case $k_2 e_T = k_0$ ($k_1 \neq 0$, $k_2 \neq 0$), from the
  quartic center-manifold equation $\dot{y}_3 = -\frac{(k_{-1} + k_2) k_2 e_T}{k_1} y_3^4 + \cdots$,
  the text concludes that $P_1$ is a degenerate attracting node and thus attracts all solutions
  starting in the first quadrant.
- **Discrepancy**: For nonnegative parameters with $k_1, k_2 \neq 0$ and $e_T > 0$ (which is also
  needed so $k_0 = k_2 e_T > 0$ and `r.stationarySet = ∅`), the quartic NFIM expansion
  (`poincareU1_critical_nfim_quartic`) is indeed accurate, $P_1$ is locally asymptotically stable on
  the closed upper hemisphere $S^2 \cap \{X_3 \ge 0\}$
  (`isSphereAsymptoticallyStableOn_upper_equatorP1_of_critical`), and all solutions starting in the
  first quadrant converge to $P_1$ (`tendsto_equatorP1_of_critical_firstQuadrant`,
  `tendsto_sphereField_equatorP1_of_critical`). However, because the leading degree $4$ of
  $-((k_{-1} + k_2) k_2 e_T / k_1) y_3^4$ is even, trajectories in the lower half-plane $\{x_3 < 0\}$
  ($\{X_3 < 0\}$) move away from $(0, 0)$, so on the full chart $U_1$ and full Poincaré sphere $S^2$
  the equilibrium $P_1$ is a saddle-node rather than an attracting node.
- **Formal counterexample**: In [`EquatorEquilibria.lean`](Papers/arxiv_2101_05532/EquatorEquilibria.lean),
  `not_isSphereStableOn_equatorP1_of_critical` and
  `not_isLyapunovStable_poincareU1Field_zero_of_critical` prove full-neighborhood instability, and
  `exCritical_saddleNode_witness` instantiates this jointly with strict parameter positivity and
  upper-hemisphere asymptotic stability on `exCritical = ⟨3, 1, 1, 3, 1⟩`.
