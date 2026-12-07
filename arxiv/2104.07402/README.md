# SIRSi-Vaccine Dynamical Model for Covid-19 Pandemic (`arXiv:2104.07402v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compartmental ODE models, equilibrium analyses, cubic Routh–Hurwitz
stability criteria, vaccination threshold bifurcations, and municipal parameter regimes of
`arXiv:2104.07402v1`.

## Source & Attribution

- **Title**: SIRSi-Vaccine dynamical model for Covid-19 pandemic
- **Authors**: Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira
- **Copyright**: Copyright © 2021 Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and
  José R. C. Piqueira (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2104.07402 (formalized version: `arXiv:2104.07402v1`, submitted
  2021-04-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_07402.lean` and
  `Papers/arxiv_2104_07402/*.lean`) and this companion `README.md` are an AI-generated
  formalization adapted from `arXiv:2104.07402v1`, translating the paper's mathematical definitions,
  ODE systems, equilibrium analyses, and municipal parameter tables into machine-checked Lean 4
  definitions and proofs. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

- **Analytical scope (Sections 2, 3, and 6)**: Every compartmental ODE model (unnormalized 4D
  `SIRSi`, normalized 4D `SIRSi`, reduced 3D `SIRSi` on
  $\Omega = \{(s, i, s_{\mathrm{ick}}) \in \mathbb{R}_+^3 \mid s + i + s_{\mathrm{ick}} \le 1\}$,
  normalized 4D `SIRSi-Vaccine`, and reduced 3D `SIRSi-Vaccine`), population-scaling and
  simplex-reduction trajectory equivalences, forward simplex invariance, global forward existence
  and uniqueness on $[0, \infty)$, disease-free and endemic equilibrium classifications,
  Fréchet-derivative Jacobian matrices, characteristic polynomials, Routh–Hurwitz identities, and
  nonlinear local asymptotic / exponential stability and Lyapunov instability theorems are formalized
  in full inside `namespace Papers.arxiv_2104_07402`. In addition, local asymptotic stability of
  the vaccinated endemic equilibrium $P_{e2}$ for $\omega < (R_0 - 1)(\mu + \gamma)$ ($\psi > 0$),
  which Section 3.2 inferred numerically, is proved analytically via the cubic Routh–Hurwitz
  criterion.
- **Empirical & numerical procedures (Sections 4 and 5)**: Empirical Trust-Region-Reflective
  least-squares curve fitting against external SEADE mobile-phone isolation and confirmed-case
  datasets in Section 4 and finite-time numerical trajectory plots in Section 5 are empirical /
  numerical procedures outside formal proof scope. Instead, `CityParameters.lean` and
  `CityBenchmarks.lean` formalize the exact rational parameter tables (``,
  ``, ``) and prove global trajectory well-posedness,
  exact critical social-distancing and vaccination thresholds, cross-city ordering and
  re-susceptibility ratios, and all analytical equilibrium existence and stability/instability
  regimes discussed in Sections 5 and 6 for Santos, Campinas, and São Paulo.

## Module Structure & Source Correspondence

| Source section (`arXiv:2104.07402v1`) | Lean module | Mathematical contents |
| :--- | :--- | :--- |
| Umbrella | `Papers/arxiv_2104_07402.lean` | Public re-export of all paper modules |
| Section 2 (``, Eqs. 1–9) | `Papers/arxiv_2104_07402/Models.lean` | 4D and reduced 3D `SIRSi` and `SIRSi-Vaccine` ODE vector fields on `EuclideanSpace ℝ (Fin 4)` and `EuclideanSpace ℝ (Fin 3)`, $R_0$, population conservation, scaling and hyperplane-reduction trajectory equivalences, simplex invariance, and global forward well-posedness |
| Section 3 (``) | `Papers/arxiv_2104_07402/StabilityBridges.lean` | 3D Poincaré–Lyapunov Hurwitz stability bridge, simplex-relative supercritical disease-free instability bridge, and Chetaev / positive-determinant instability bridge |
| Section 3.1 (``, Eqs. 10–19) | `Papers/arxiv_2104_07402/SIRSiEquilibria.lean` | Equilibria $P_{df1}$ and $P_{e1}$ ($\varphi$), complete zero-set classification, Fréchet Jacobian, disease-free spectrum and stability/instability/boundary-$R_0=1$ theorems, endemic cubic characteristic polynomial, Routh–Hurwitz identity $b_1$, and nonlinear local asymptotic stability of $P_{e1}$ |
| Section 3.2 (``, Eqs. 20–24, 27–28) | `Papers/arxiv_2104_07402/SIRSiVaccineEquilibria.lean` | Equilibria $P_{df2}$ and $P_{e2}$ ($\psi$), vaccination threshold $\omega_{\mathrm{crit}} = (R_0 - 1)(\mu + \gamma)$, simplex feasibility characterizations, transcritical coincidence at $\omega = \omega_{\mathrm{crit}}$, and Fréchet Jacobian |
| Section 3.2 (``, Eqs. 25–28) & Section 6 | `Papers/arxiv_2104_07402/SIRSiVaccineStability.lean` | Disease-free spectrum ($\lambda_1, \lambda_2, \lambda_3$) and stability/instability/critical-boundary theorems, analytical cubic Routh–Hurwitz proof of local asymptotic stability of $P_{e2}$, supercritical-$\omega$ instability disproof of $P_{e2}$, and transcritical dichotomy |
| Sections 4–5 (``, Tables 1–3) | `Papers/arxiv_2104_07402/CityParameters.lean` | Exact fitted rational parameter sets and initial states for Santos, Campinas, and São Paulo, global forward well-posedness, $R_0$ and threshold bounds, $\omega_{\mathrm{crit}}$ and $\gamma$ cross-city comparisons, and $R_0(\theta)$ threshold equivalences |
| Sections 5–6 (``, ``) | `Papers/arxiv_2104_07402/CityBenchmarks.lean` | Vaccination-free and vaccination dynamical stability/instability regimes, low-isolation trade-offs, cross-city contrast at $\omega = 0.01$, and concrete municipal counterexamples for source statement discrepancies |

## Formalization Notes

All numbered model equations, equilibrium formulas, Jacobian matrices, characteristic polynomials,
and Routh–Hurwitz identities in Sections 2 and 3 hold verbatim as written. Three minor notation
and boundary discrepancies in `arXiv:2104.07402v1` (`CovidVaccine.tex`) are documented below with
compiling Lean 4 counterexamples and repaired statements in `namespace Papers.arxiv_2104_07402`:

1. **Subscript Notation Following Eq. `\ref{eq:eigP2-2-estabilidade}` (`CovidVaccine.tex`, Section 3.2, lines 736–746, `arXiv:2104.07402v1`)**:
   - **Source text**: Following the disease-free eigenvalues $\lambda_1 = -(\gamma + \mu + \omega)$,
     $\lambda_2 = -(\beta_1 + \beta_2 + \mu) + \alpha(1 - \theta)\frac{\mu + \gamma}{\mu + \gamma + \omega}$,
     and $\lambda_3 = -(\beta_3 + \mu)$ of $P_{df2}$ (``–``),
     line 736 writes *"However, $\lambda_3$ is negative only if the condition in
     `\ref{eq:eigP2-2-estabilidade}` holds true"*, and line 746 concludes *"if condition
     `\ref{eq:eigP2-2-estabilidade}` holds, the point $P_{e2}$ is locally asymptotically stable"*
     (similarly, Section 3.1 line 642 writes $P_3$ typographically for $P_{e1}$).
   - **Mathematical resolution**: Under positive parameters, $\lambda_3 = -(\beta_3 + \mu)$ is
     unconditionally negative regardless of whether `\ref{eq:eigP2-2-estabilidade}`
     ($\omega > (R_0 - 1)(\mu + \gamma)$) holds; it is $\lambda_2$ (``) whose
     negativity is equivalent to `\ref{eq:eigP2-2-estabilidade}`. Likewise,
     `\ref{eq:eigP2-2-estabilidade}` is the local asymptotic stability condition for the
     **disease-free** equilibrium $P_{df2}$ (as used consistently in Sections 5–6, lines 986,
     1059, 1120, and 1159). When $\omega > (R_0 - 1)(\mu + \gamma)$, the algebraic point $P_{e2}$
     has $\psi < 0$ (hence negative infectious coordinates $i^\ast, s_{\mathrm{ick}}^\ast < 0$,
     outside the biological simplex $\Omega$) and positive Jacobian determinant $\det J(P_{e2}) > 0$,
     so $P_{e2}$ possesses a positive real eigenvalue and is neither Lyapunov stable nor locally
     asymptotically stable even in $\mathbb{R}^3$.
   - **Lean counterexamples**:
     `Papers.arxiv_2104_07402.not_threshold_of_sirsiVaccineEig3_neg`,
     `Papers.arxiv_2104_07402.not_isLyapunovStable_sirsiVaccineEndemic_of_gt`, and
     `Papers.arxiv_2104_07402.not_isLocallyAsymptoticallyStable_sirsiVaccineEndemic_of_gt` in
     `Papers/arxiv_2104_07402/SIRSiVaccineStability.lean`, together with the concrete municipal
     specialization `Papers.arxiv_2104_07402.santos_line746_counterexample` in
     `Papers/arxiv_2104_07402/CityBenchmarks.lean` (evaluated on the paper's Santos parameters
     `\ref{tab:fit_santos}` at $\omega = 1 / 10$ and $\omega = 0$).
   - **Repaired statements**:
     `Papers.arxiv_2104_07402.sirsiVaccineEig2_neg_iff` and
     `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree` in
     `Papers/arxiv_2104_07402/SIRSiVaccineStability.lean`.

2. **Boundary Equality $\omega = (R_0 - 1)(\mu + \gamma)$ in Eq. `\ref{eq:endemic_equil_exist_cond-omega}` vs. Instability of $P_{df2}$ (`CovidVaccine.tex`, Section 3.2, lines 748–755 & Section 6, lines 1160–1161, `arXiv:2104.07402v1`)**:
   - **Source text**: Eq. `\ref{eq:endemic_equil_exist_cond-omega}` states the endemic existence
     condition with a weak inequality $\omega \le (R_0 - 1)(\mu + \gamma)$, and Section 6 (lines
     1160–1161) summarizes that this endemic existence condition implies instability of the
     disease-free equilibrium $P_{df2}$.
   - **Mathematical resolution**: For $\omega \ge 0$ and positive rates,
     $\omega \le (R_0 - 1)(\mu + \gamma)$ characterizes membership $P_{e2} \in \Omega$, but at
     equality $\omega = (R_0 - 1)(\mu + \gamma)$ one has $\psi = 0$, so $P_{e2}$ coalesces with
     $P_{df2}$ ($i^\ast = s_{\mathrm{ick}}^\ast = 0$, with no positive infected fraction) and the
     critical eigenvalue at $P_{df2}$ vanishes ($\lambda_2 = 0$). Moreover, $P_{df2}$ is **not**
     unstable on $\Omega$ at equality: for every $\omega \ge 0$ satisfying
     $\omega = (R_0 - 1)(\mu + \gamma)$ (both for $\omega > 0$ and at $\omega = 0$ with $R_0 = 1$),
     $P_{df2}$ is Lyapunov stable relative to $\Omega$. Strict inequality
     $\omega < (R_0 - 1)(\mu + \gamma)$ (with $\omega \ge 0$) is the exact condition for both a
     strictly positive endemic equilibrium ($P_{e2} \in \Omega$ with $i^\ast > 0$) and Lyapunov
     instability of $P_{df2}$.
   - **Lean counterexamples**:
     `Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold` in
     `Papers/arxiv_2104_07402/SIRSiVaccineStability.lean`,
     `Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiDiseaseFree_of_R0_eq_one` in
     `Papers/arxiv_2104_07402/SIRSiEquilibria.lean`, and the concrete municipal specialization
     `Papers.arxiv_2104_07402.santos_boundary_coalescence_counterexample` in
     `Papers/arxiv_2104_07402/CityBenchmarks.lean` (establishing coalescence $P_{e2} = P_{df2}$ and
     Lyapunov stability of $P_{df2}$ relative to $\Omega$ directly on the unmodified Table 1 Santos
     parameters `\ref{tab:fit_santos}` at $\omega = \omega_{\mathrm{crit}} > 0$ and at
     $(\theta, \omega) = (\theta_{\mathrm{crit}}, 0)$).
   - **Repaired statements**:
     `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_iff`,
     `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff`, and
     `Papers.arxiv_2104_07402.sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff` in
     `Papers/arxiv_2104_07402/SIRSiVaccineEquilibria.lean`;
     `Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold` and
     `Papers.arxiv_2104_07402.not_isLyapunovStable_sirsiVaccineDiseaseFree_of_lt` in
     `Papers/arxiv_2104_07402/SIRSiVaccineStability.lean`.

3. **Rounded Social-Distancing Threshold $\theta = 0.5$ for São Paulo (`CovidVaccine.tex`, Section 5.3, lines 1120–1122, `arXiv:2104.07402v1`)**:
   - **Source text**: Discussing the vaccination-free ($\omega = 0$) simulations for São Paulo
     (`\ref{tab:fit_saopaulo}`), lines 1120–1122 write: *"It can be seen that for $\theta > 0.5$ the
     disease free equilibrium point is stable, i.e., condition `\ref{eq:eigP2-2-estabilidade}`
     holds true."*
   - **Mathematical resolution**: While for Santos
     ($\theta_{\mathrm{crit}} = 375958 / 775985 \approx 0.4845$) and Campinas
     ($\theta_{\mathrm{crit}} = 188243 / 388260 \approx 0.4848$) the critical social-distancing
     index lies slightly below $0.5$, for the fitted São Paulo parameters
     (`\ref{tab:fit_saopaulo}`: $\alpha = 0.811656$, $\beta_1 = \beta_2 = 0.2$,
     $\mu = 0.000036$) the exact vaccination-free threshold is
     $$\theta_{\mathrm{crit}} = 1 - \frac{\beta_1 + \beta_2 + \mu}{\alpha} = \frac{102905}{202914} \approx 0.507136 > 0.5.$$
     On the narrow interval $\theta \in (0.5, 102905 / 202914)$ (for example $\theta = 0.505$,
     while the discrete plotted curve above $0.5$ in Fig. 15
     (`\ref{fig:casos_confirmados_saopaulo_theta_var}`) uses $\theta = 0.7$), one still has
     $R_0(\theta) > 1$, so condition `\ref{eq:eigP2-2-estabilidade}` at $\omega = 0$ fails and
     $P_{df1}$ remains unstable.
   - **Lean counterexample**:
     `Papers.arxiv_2104_07402.saoPaulo_line1120_counterexample` in
     `Papers/arxiv_2104_07402/CityBenchmarks.lean` (showing that at $\theta = 505 / 1000 \in
     (1 / 2, 1)$ and $\omega = 0$ for the Table 3 São Paulo parameters,
     `\ref{eq:eigP2-2-estabilidade}` fails and $P_{df1}$ is Lyapunov unstable both on $\Omega$ and
     in $\mathbb{R}^3$).
   - **Repaired statements**:
     `Papers.arxiv_2104_07402.saoPauloThetaCrit_eq` and
     `Papers.arxiv_2104_07402.saoPaulo_R0_lt_one_iff` in
     `Papers/arxiv_2104_07402/CityParameters.lean`, and
     `Papers.arxiv_2104_07402.saoPaulo_sirsi_diseaseFree_of_thetaCrit_lt` in
     `Papers/arxiv_2104_07402/CityBenchmarks.lean`. (Similarly, where Sections 5.1–5.3 summarize
     discrete simulation curves via rounded inequalities such as $\theta < 0.5$ or $\omega < 0.1$,
     `Papers.arxiv_2104_07402.santos_campinas_below_one_half_diseaseFree`,
     `Papers.arxiv_2104_07402.vaccine_one_hundredth_city_contrast`, and the
     city-specific `*_of_omegaCrit_lt` / `*_of_lt_omegaCrit` theorems in `CityBenchmarks.lean`
     capture the exact thresholds $\theta_{\mathrm{crit}}^{\mathrm{Santos}},
     \theta_{\mathrm{crit}}^{\mathrm{Camp}} < 0.5$ and $\omega_{\mathrm{crit}} \in
     (0.0041, 0.0135)$.)
