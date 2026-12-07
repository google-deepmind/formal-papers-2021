# Hunting $\varepsilon$: The Origin and Validity of Quasi-Steady-State Reductions in Enzyme Kinetics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Justin Eilertsen, Malgorzata Anna Tyczynska, and Santiago Schnell,
*"Hunting $\varepsilon$: The origin and validity of quasi-steady-state reductions in enzyme kinetics"*
(`arXiv:2109.03957v2`), verified under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `sm_12-preprint.tex` of Justin Eilertsen, Malgorzata Anna Tyczynska, and Santiago Schnell, *"Hunting $\varepsilon$: The origin and validity of quasi-steady-state reductions in enzyme kinetics"* (`arXiv:2109.03957v2`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2109_03957` verified under standard Lean axioms. Equation numbers below follow the sequential `article` + `amsmath` numbering compiled from `sm_12-preprint.tex`.

1. **Section 3.2, Equations (32)–(33) — Missing factor of `2` on $\pm k_1^\star z c$ off $c = 0$.**
   Under $e = E_T - z - 2c$ (Equation (6)), substituting $k_1 = \varepsilon k_1^\star$ into `iazaZCField` (Equations (31a)–(31b)) yields $e z = (E_T - z) z - 2 z c$, so the $O(\varepsilon)$ perturbation vector contains $\pm 2 k_1^\star z c$ rather than $\pm k_1^\star z c$. Because the Fenichel projection $\Pi^{M}$ evaluates the perturbation on the critical manifold $M_0 = \{(z, c) \mid c = 0\}$, both vectors agree on $M_0$ and induce the same reduced `sQSSA` rate equation (Equation (35)).
   - *Counterexample off $c = 0$*: `erratum_spf_pi1_counterexample` (`TikhonovFenichel.lean`) at $(z, c, e, w) = (1, 1, 1, 0)$ with $(0, 1) \in \Lambda^*$.
   - *Repaired decomposition and reduction*: `iazaZCField_smallK1_eq` and `pi1_fenichelReducedField_eq` (`TikhonovFenichel.lean`).

2. **Section 3.2, Equation (39) — Sign in the $k_1 = 0$ fast-layer integral.**
   In the $k_1 = 0$ layer problem $\dot{z} = k_{-1} c$, $\dot{c} = -(k_{-1} + k_2) c$, eliminating $c$ gives $\dot{z} = -(k_{-1} / (k_{-1} + k_2)) \dot{c}$, so $z(t) - z(0) = -(K_S / K_M)(c(t) - c(0))$ rather than $+(K_S / K_M)(c(t) - c(0))$ whenever $c(0) \ne 0$ (for experimental initial data $c(0) = 0$ at $t = 0$, both evaluate to $z(0)$).
   - *Counterexample*: `erratum_eq39_layer_sign_counterexample` (`TikhonovFenichel.lean`) at $(z(0), c(0)) = (1, 1)$ with $E_T = 4$ ($e(0) = 1 > 0$).
   - *Repaired layer trajectory*: `smallK1_layer_solution` (`TikhonovFenichel.lean`).

3. **Section 3.2, Equation (42a) — Initial condition $z(0) = z_0 - \lambda_Z$ for the reduced $z$-equation.**
   Equation (42a) sets $z(0) = z_0 - \lambda_Z$ unconditionally, whereas for $0 \le e_0 < z_0$ the $k_2 = 0$ fast layer along $w \equiv 0$ converges to $c = h^-(0; K_S) < h^-(w_T; K_S) = \lambda_Z$, giving $z \to z_0 - h^-(0; K_S)$ (and $z_0 - \lambda_Z < 0$ is possible when $e_0 = 0 < z_0$).
   - *Counterexample*: `erratum_pqssa2_counterexample` (`TikhonovFenichel.lean`).
   - *Repaired layer limit*: `smallK2_layer_convergence` (`TikhonovFenichel.lean`).

4. **Appendix (Fenichel reduction in the small $k_2$ limit) — Omitted minus signs in $f(z, c)$ and $G(z, c)$.**
   The first Appendix subsection writes $f(z, c) := k_1(E_T - z)z + (k_{-1} + 2 k_1 z)c$ and $G(z, c) = [0, k_2^\star c]^T$, which neither vanish on the critical curve $c = (E_T - z)z / (K_S + 2z)$ nor reconstruct $f(z, c) N + \varepsilon G(z, c) = \text{iazaZCField}$; the exact factorization uses $f(z, c) = k_1(E_T - z)z - (k_{-1} + 2 k_1 z)c$ and $G(z, c) = [0, -k_2^\star c]^T$, yielding the stated slow-$w$ $z$-reduction in Equation (36) (also Equation (42a)).
   - *Counterexample*: `erratum_appendixA_counterexample` (`TikhonovFenichel.lean`) at $(z, c, e, w) = (1, 1, 1, 0)$ with $(0, 1) \in \Lambda^*$.
   - *Repaired factorization and Fenichel projection*: `iazaZCField_smallK2_eq` and `appA_fenichelReducedField_eq_slowWZQSSA` (`TikhonovFenichel.lean`).

5. **Section 5.2, Proposition 3 — Trapping domain $\Lambda^*$ vs. $\Lambda$.**
   Proposition 3 states that if $z_0 \le e_0$ and $(c, w) \in \Lambda$, then $\mathcal{Z}(T)^2 \le \mathcal{Z}(0)^2 \exp((\varepsilon_{\ddagger} - 1) T / \varepsilon_{\ddagger})$. Its proof invokes $c \le \lambda_Z$, which holds on the compact sub-trapping domain $\Lambda^* = \{(w, c) \in \Lambda \mid c \le \lambda_Z\}$ rather than all of $\Lambda$.
   - *Counterexample on $\Lambda \setminus \Lambda^*$*: `prop3_counterexample_on_lambda` (`NormalHyperbolicity.lean`) at $k_1 = k_2 = z_0 = e_0 = 1, k_{-1} = 0$ with initial data $(w(0), c(0)) = (0, 3/4) \in \Lambda \setminus \Lambda^*$.
   - *Amended theorem on $\Lambda^*$*: `prop3_branch1Error_sq_le` and `prop3_branch1Error_sq_le_init_zero` (`NormalHyperbolicity.lean`).

6. **Section 5.2, Proof of Proposition 4 and Equation (73), and Section 5.3, Equation (76) — Factor of $1/2$ in $d_{\mathcal{B}} = c_T - \lambda_Z$.**
   Because $c_T = E_T / 2$ and $\lambda_Z = h^-(w_T) = (K_M + E_T - \sqrt{K_M^2 + 2 E_T K_M}) / 2$, their vertical difference is $d_{\mathcal{B}} = (\sqrt{K_M^2 + 2 E_T K_M} - K_M) / 2 \le \frac{1}{2}\sqrt{2 E_T K_M}$ rather than the unhalved $\sqrt{K_M^2 + 2 E_T K_M} - K_M \le \sqrt{2 E_T K_M}$ written in the proof of Proposition 4 and in Equation (76). Under the dimensionless rescaling $\widehat{c} = 2 c / E_T$, dividing the halved upper bound $\frac{1}{2}\sqrt{2 E_T K}$ by $E_T / 2$ removes the prefactor $2$ in Equation (73), giving $\sqrt{2 K / E_T} = \sqrt{\widehat{\varepsilon}}$ while preserving $1 - \widehat{c} \ge (\sqrt{K_M^2 + 2 E_T K_M} - K_M) / E_T$ and the $\mathcal{O}(\sqrt{\widehat{\varepsilon}})$ scaling law of Proposition 4.
   - *Counterexample to unhalved $d_{\mathcal{B}}$*: `prop4_unhalved_counterexample` (`BifurcationImperfection.lean`) at the apex $(w_T, \lambda_Z) \in \Lambda^*$.
   - *Amended formula and Proposition 4 bound*: `bifurcationGap_eq_half_sub` and `prop4_bifurcation_distance` (`BifurcationImperfection.lean`).

7. **Section 5.2, Unnumbered Display Between Equations (73) and (75) — Slow-time transient exponent $-T / \varepsilon_{\ddagger}$ vs. $-T / \varepsilon$.**
   Rewriting Proposition 1's dimensional decay factor $\exp(-k_1 \varphi t)$ in slow time $T = k_2 t$ for $k_{-1} = 0$ gives $-k_1 \varphi t = -(k_1 \varphi / k_2) T = -T / \varepsilon_{\ddagger}$, whereas the unnumbered display writes $\exp(-T / \varepsilon)$. When $k_2 / (k_1 E_T) \gg 1$, $\varepsilon \ll \varepsilon_{\ddagger}$ and $\exp(-T / \varepsilon)$ underpredicts the transient layer.
   - *Counterexample to $-T / \varepsilon$*: `erratum_ub_slowTime_exponent_counterexample` (`BifurcationImperfection.lean`) from experimental initial data $(0, 0) \in \Lambda^*$ at $k_1 = 1, k_{-1} = 0, k_2 = 100, z_0 = e_0 = 1$.
   - *Repaired slow-time bound*: `scaled_tqssaError_sq_le_slowTime` (`BifurcationImperfection.lean`).

## Source & Attribution

- **Title**: *Hunting $\varepsilon$: The origin and validity of quasi-steady-state reductions in enzyme kinetics*
- **Author(s)**: Justin Eilertsen, Malgorzata Anna Tyczynska, Santiago Schnell
- **Copyright**: Copyright © 2021 Justin Eilertsen, Malgorzata Anna Tyczynska, Santiago Schnell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03957 (`arXiv:2109.03957v2`); DOI: https://doi.org/10.1137/20M135073X; SIAM Journal on Applied Dynamical Systems, Volume 20, Issue 4 (2021), 2450–2481.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the chemical reaction network structure, phase-plane geometry, Tikhonov–Fenichel singular perturbation reductions ($\pi_1^\star$, $\pi_2^\star$, $\pi^\ddagger$), fast-layer limits, transcritical normal form and quadratic center manifold reduction, invariant-manifold energy dissipation and Grönwall error bounds, loss of normal hyperbolicity, irreversible faux Canard invariance, contraction toward $\mathcal{S}_1$, dimensionless slow-time rescalings, bifurcation-point separation bounds, reversible dynamic imperfection, and Table 1 timescale-ratio qualifiers across Sections 1–6 and the Appendix of `arXiv:2109.03957v2`.
- **Empirical / numerical plot boundary**: Numerical phase-portrait trajectory overlays in Figures 3–9 are represented via proved analytical trajectory bounds and certified rational bounds at the exact parameter values reported in the figure captions (`fig4_benchmark_small_eps1`, `fig5_top_and_bottom_benchmarks`, `prop1_nonvacuous_fig4`, `prop1_nonvacuous_fig5`, `fig7_intended_domain_benchmark`, `fig8_timescale_ordering`).

## Module Map

- `Papers/arxiv_2109_03957.lean` — Top-level umbrella module re-exporting all six leaf modules in `namespace Papers.arxiv_2109_03957`.
- `Papers/arxiv_2109_03957/Defs.lean` — Canonical mass-action reaction networks (`iazaNetwork`, `iazaIrreversibleNetwork`), 4D/3D/`(z, c)`/`(w, c)` ODE vector fields, kinetic constants ($K_M$, $K_S$, $K$), nullclines $h^\pm(w)$, equilibria $x^{(1)}$ and $x^{(2)}$, transcritical point $(w_T, c_T)$, invariant polygons $\Lambda$ and $\Lambda^*$, critical branches $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_0$, classical/standard/total/reverse QSSA reductions, and dimensionless parameters $\varepsilon_1, \varepsilon_2, \varepsilon_{\ddagger}, \varepsilon$.
- `Papers/arxiv_2109_03957/PhasePlane.lean` — Section 2: Feinberg deficiency zero (`feinbergDeficiency_iazaNetwork`), stoichiometric conservation laws and orthant nonnegativity, exact 4D/3D/`(z, c)`/`(w, c)` global ODE trajectory equivalences, nullcline factorization, nonlinear local asymptotic stability of $x^{(1)}$ and saddle instability of $x^{(2)}$, extrema of $h^-(w)$, compactness, convexity, positive invariance, and global forward existence and uniqueness on $\Lambda$ and $\Lambda^*$, and classical QSS reductions.
- `Papers/arxiv_2109_03957/TikhonovFenichel.lean` — Section 3, Section 4 (small-$E_T$ limit), and Appendix: Fenichel oblique projections and reduced vector fields at $\pi_1^\star$ (`pi1_fenichelReducedField_eq`) and $\pi_2^\star$ (`wcStandard_fenichelReducedField_eq_totalWQSSA`, `appA_fenichelReducedField_eq_slowWZQSSA`), layer trajectories and closed-form logistic `sQSSA` solution (`standardZQSSASol_isGlobalForwardODESol`), loss of normal hyperbolicity at $\pi^\ddagger$ (`piDagger_loss_of_normalHyperbolicity`), and transcritical quadratic center manifold tangency and uniqueness (`tangencyResidual_centerManifoldQuad_eq`, `centerManifoldQuad_unique_coeffs`, `iazaZCField_on_centerManifold`).
- `Papers/arxiv_2109_03957/ErrorBounds.lean` — Section 4 and Section 6: ordering of $\gamma, \mu, \varphi, \lambda_Z$, constrained `IsLeast`/`IsGreatest` bounds on $\Lambda^*$, quadratic energy derivative identity and Grönwall estimates (`gronwall_tqssaError_sq_le`, `prop1_tqssaError_sq_le`, `scaled_tqssaError_sq_le`, `limsup_tqssaError_sq_le`), unit-interval bounds and TFPV limits of $\varepsilon_1, \varepsilon_2, \varepsilon_{\ddagger}, \varepsilon$, and Table 1 qualifiers (`table1QualifierSQSSA`, `table1QualifierRQSSA`, `table1QualifierTQSSA`).
- `Papers/arxiv_2109_03957/NormalHyperbolicity.lean` — Section 5.1 and Section 5.2 (part 1): singular layer problem at $k_{-1} = k_2 = 0$, Proposition 2 transcritical stability exchange (`prop2_layer_stability_exchange`), uniform attraction when $z_0 < e_0$ (`critBranch1_uniform_attracting_of_lt`), irreversible faux Canard invariance and crossing time (`isPositivelyInvariant_critBranch1`, `fauxCanard_transcritical_traversal`), equilibrium linearization at $x^{(1)}$, Proposition 3 exponential contraction toward $\mathcal{S}_1$ on $\Lambda^*$ (`prop3_branch1Error_sq_le`), and symmetric dimensionless slow-time scaling (`dimEqualWCField`, `epsDagger_eq_sqrt_epsStar_div`, `fig8_timescale_ordering`).
- `Papers/arxiv_2109_03957/BifurcationImperfection.lean` — Section 5.2 (part 2) and Section 5.3: general dimensionless slow-time scaling (`dimGeneralWCField`), Proposition 4 separation from $(w_T, c_T)$ (`bifurcationGap_eq_half_sub`, `prop4_bifurcation_distance`), slow-time nullcline-tracking inequality (`scaled_tqssaError_sq_le_slowTime`), $\varepsilon \sim \sqrt{K / (2 E_T)}$ asymptotics (`epsTotal_le_sqrt_vanSlyke_div`, `tendsto_epsTotal_div_sqrt_vanSlyke`), reversible layer splitting and uniform normal hyperbolicity for $k_2 = 0 < k_{-1}$ (`reversible_nullcline_gap`, `reversibleLayer_uniform_hyperbolicity`), loss of $\mathcal{S}_1$ positive invariance (`not_isPositivelyInvariant_critBranch1_of_pos`), and $\mathcal{S}_1$–$h^-(w)$ bounds (`branch1_sub_nullclineMinus_bounds`).
- `PaperLib/Analysis/ODE/FenichelProjection.lean` — Paper-independent theory of Fenichel oblique projections, factored critical manifolds, matrix-factored projections, and standard fast-slow projections in `namespace ODE`.
