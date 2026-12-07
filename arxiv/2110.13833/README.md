# Confined Klein–Gordon Oscillator in (2+1)-Dimensional Gürses and Pseudo-Gürses Spacetimes (`arXiv:2110.13833v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical discrepancies observed while formalizing Omar Mustafa, *Confined Klein-Gordon oscillator from a (2+1)-dimensional Gürses to a Gürses or a pseudo-Gürses space-time backgrounds: Invariance and isospectrality* (`arXiv:2110.13833v2`, compiled source `Gurses-PDM.tex`), are documented below.

---

### 1. Section 2, Eqs. (17), (19)–(21): Insufficiency of $\gamma' = 4n_r + \alpha' + 2$ for Polynomial Truncation and $L^2$ Normalizability when $(A, B) \neq (0, 0)$

- **Compiled location**: `Gurses-PDM.tex:229-246`, Eqs. (19)–(21).
- **Source statement discrepancy**: After writing the exact radial Cornell wave function in Eq. (17) as
  $$R(r) \sim r^{|\tilde{\ell}| + 1/2} \exp\!\left(-\frac{\beta^2 r^2 + 2Am r}{2\beta}\right) H_B(\alpha', \beta', \gamma', \delta'; \sqrt{\beta}\,r),$$
  with $\alpha' = 2|\tilde{\ell}|$, $\beta' = 2mA / \beta^{3/2}$, $\gamma' = (A^2 m^2 + \tilde{\lambda}\beta^2)/\beta^3$, and $\delta' = 4mB / \sqrt{\beta}$, the paper specializes to $A = B = 0$ ($\beta' = \delta' = 0$) in Eq. (18), obtains the Kummer termination condition $\gamma' = 4n_r + \alpha' + 2$ ($n_r \in \mathbb{N}$) in Eq. (19), and then adopts Eq. (19) in the general Cornell case $(A, B) \neq (0, 0)$ as the condition yielding a finite polynomial $H_B$ and a bounded, square-integrable physical state, deriving Eqs. (20)–(21).

  When $(A, B) \neq (0, 0)$, however, $\gamma' - \alpha' - 2 = 4n_r$ is only the leading-degree cancellation condition (`SpecialFunctions.bhe_poly_deg_cond` in `PaperLib.Analysis.SpecialFunctions.BiconfluentHeun`) and is not sufficient for $H_B(\alpha', \beta', \gamma', \delta'; z)$ to terminate as a polynomial or produce a bounded/$L^2(0, \infty)$ radial solution. Already for $n_r = 0$ ($\gamma' = \alpha' + 2$), any nonzero constant polynomial solution requires $\delta' + (1 + \alpha')\beta' = 0$ (`SpecialFunctions.bhe_const_cond`), so no nonzero polynomial can solve the Cornell biconfluent Heun ODE at $n_r = 0$ whenever $\beta > 0$, $mA \ge 0$, $mB \ge 0$, and $(mA, mB) \neq (0, 0)$ (`cornell_bhe_const_obstruction` and `cornell_bhe_no_poly_zero_nr` in [`CornellHeunAndSpectrum.lean`](Papers/arxiv_2110_13833/CornellHeunAndSpectrum.lean)). Furthermore, when $\alpha' \ge 0$, $\beta' > 0$, $\delta' > 0$, and $\gamma' = \alpha' + 2$, the power series $H_B$ has strictly positive Taylor coefficients and grows faster than $\exp(r^2 / 2 + \kappa r)$ for every $\kappa \in \mathbb{R}$ (`SpecialFunctions.tendsto_exp_neg_mul_biconfluentHeun_atTop`).

- **Compiled Lean counterexample** (`erratum1_counterexample_energyEq`, `erratum1_counterexample_tendsto_atTop`, `erratum1_counterexample_unbounded_not_l2` in [`CornellHeunAndSpectrum.lean`](Papers/arxiv_2110_13833/CornellHeunAndSpectrum.lean)):
  Choose the standing-assumption parameters $m = \eta = A = B = 1$, $\Omega = 0$, $\ell = 0$, $n_r = 0$, and the positive energy root $E = \sqrt{9/2 + 4\sqrt{2}}$ (giving $\beta = \sqrt{2}$, $|\tilde{\ell}| = 1$, $\tilde{\lambda} = 6\sqrt{2} - 1/2$, $\alpha' = 2$, $\gamma' = 4 = \alpha' + 2$). The formalization proves jointly:
  1. `energyEq 1 1 1 1 0 0 0 E` holds (`E = energyPos 1 1 1 1 0 0 0`);
  2. `cornellHeunRadial` solves the radial Cornell ODE Eq. (15) on $(0, \infty)$ and `separatedWavefun E 0 R` solves the 3D covariant KG-oscillator PDE Eq. (7) on $\mathbb{R} \times (0, \infty) \times \mathbb{R}$;
  3. `cornellHeunRadial` diverges to $+\infty$ as $r \to +\infty$, is unbounded (`¬ BddAbove (Set.range R)`), and is not square-integrable on $(0, \infty)$ (`¬ IntegrableOn (fun r ↦ R r ^ 2) (Set.Ioi 0)`).

- **Sharp formalization / repair**: In [`CornellHeunAndSpectrum.lean`](Papers/arxiv_2110_13833/CornellHeunAndSpectrum.lean) and [`EnergySpectrum.lean`](Papers/arxiv_2110_13833/EnergySpectrum.lean), the ODE/PDE solution theorem for `cornellHeunRadial` (`cornellHeunRadial_ode`, `gursesKgOscillator_cornellHeun_sol`) and the algebraic equivalences among Eqs. (19)–(21) (`gamma_alpha_relation_iff`, `cornellTildeLambda_quantization_iff`, `cornellTildeLambda_eq_energyEq_iff`) are proved directly, while polynomial truncation to generalized Laguerre $L^2$ eigenstates is proved under the exact reduction $A = B = 0$ (`cornellHeunRadial_zero_cornell_kummer`, `cornellHeunRadial_zero_cornell_eq_genLaguerre`, `gursesKgOscillator_unconfined_exact_solution`). For general $(A, B) \neq (0, 0)$, genuine polynomial termination requires the additional $(n_r + 1)$-st recurrence vanishing condition beyond Eq. (19) (for $n_r = 0$, $\delta' + (1 + \alpha')\beta' = 0$).

---

### 2. Section 5, Eq. (47): Missing $2mB / (ar + b/r)$ Term in $V_1(r)$

- **Compiled location**: `Gurses-PDM.tex:504-509`, Eq. (47), paired with Eq. (46).
- **Source statement discrepancy**: Substituting $\tilde{r}(r) = \sqrt{Q(r)}\,r = ar + b/r$ (Eq. (44)) and $m(r) = (a - b/r^2)^2$ (Eq. (45)) into the PDM effective potential Eq. (33) produces
  $$V_{\mathrm{eff}}(\tilde{r}(r)) = \frac{\tilde{\ell}^2 - 1/4}{(ar + b/r)^2} + \beta^2\left(ar + \frac{b}{r}\right)^2 + 2mA\left(ar + \frac{b}{r}\right) + \frac{2mB}{ar + b/r},$$
  with $\tilde{\ell}^2 = \ell^2 + B^2$. However, the printed formula Eq. (47) writes only
  $$V_1(r) = \frac{\tilde{\ell}^2 - 1/4}{(ar + b/r)^2} + \beta^2\left(ar + \frac{b}{r}\right)^2 + 2mA\left(ar + \frac{b}{r}\right),$$
  omitting $+2mB/(ar + b/r)$ while retaining $B^2$ inside $\tilde{\ell}^2$. Whenever $mB \neq 0$, Eq. (46) using literal $V_1(r)$ is neither equivalent to nor isospectral with Eq. (29) / Eq. (15).

- **Compiled Lean counterexample** (`pseudoGurses_literal_counterexample` in [`PdmIsospectrality.lean`](Papers/arxiv_2110_13833/PdmIsospectrality.lean)):
  Choose $m = 3/4$, $B = 4$, $A = 0$, $\Omega = 0$, $\eta = 2$, $\ell = 0$, $a = 1$, $b = -1$, and $E = \sqrt{457}/4$ (so $\tilde{\lambda} = 24$, $\beta^2 = 4$, $\tilde{\ell}^2 = 16$, and $\tilde{r}(r) = r - 1/r$ maps $(1, \infty)$ diffeomorphically onto $(0, \infty)$). Define `erratumCornellSol s = s ^ (9 / 2) * (1 + 2 / 3 * s) * Real.exp (-s ^ 2)` and its Liouville image `erratumPdmSol r = m(r)^{1/4} * erratumCornellSol (r - 1 / r)`. The formalization proves jointly:
  1. `erratumCornellSol` is $C^2$ and $L^2$-integrable on $(0, \infty)$, and solves the Cornell radial ODE Eq. (15) everywhere on $(0, \infty)$;
  2. `erratumPdmSol` is strictly positive and $L^2$-integrable on $(1, \infty)$;
  3. `erratumPdmSol` solves Eq. (46) everywhere on $(1, \infty)$ with the repaired potential `pseudoGursesV1Repaired`;
  4. `erratumPdmSol` fails literal Eq. (46) with `pseudoGursesV1Literal` (Eq. (47)) at **every** $r \in (1, \infty)$.

- **Adjusted formulation** (`pseudoGursesV1Repaired`, `pseudoGursesV1Repaired_eq_literal_of_mul_eq_zero`, `pseudoGurses_pdm_repaired_ode_iff`, `pseudoGurses_pdm_repaired_l2_isospectral` in [`PdmIsospectrality.lean`](Papers/arxiv_2110_13833/PdmIsospectrality.lean)):
  Restoring $+2mB/(ar + b/r)$ (`pseudoGursesV1Repaired`) recovers exact pointwise ODE equivalence with Eq. (15)/(29) and exact unitary $L^2$ equivalence (`pseudoGursesLiouvilleIsometryNeg` on $(\sqrt{-b/a}, \infty) \simeq (0, \infty)$ for $a > 0, b < 0$ and `pseudoGursesLiouvilleIsometryNonneg` on $(\sqrt{b/a}, \infty) \simeq (2\sqrt{ab}, \infty)$ for $a > 0, b \ge 0$), coinciding with the printed `pseudoGursesV1Literal` precisely when $mB = 0$.

## Source & Attribution

- **Title**: *Confined Klein-Gordon oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses space-time backgrounds: Invariance and isospectrality*
- **Author(s)**: Omar Mustafa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.13833 (`arXiv:2110.13833v2`); DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7; Eur. Phys. J. C (2022) 82:82
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This formalization covers Omar Mustafa's paper (`arXiv:2110.13833v2`, compiled LaTeX source `Gurses-PDM.tex`, 664 compiled lines) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All paper-specific declarations live inside `namespace Papers.arxiv_2110_13833` and are built directly on canonical shared carriers from Mathlib, TauCeti, and `PaperLib`, including:
- `Polynomial.genLaguerre`, `Polynomial.integral_genLaguerre_mul`, and `Polynomial.laguerreHilbertBasis` (`PaperLib.Analysis.OrthogonalPolynomials.*`) for radial harmonic oscillator eigenfunctions and completeness;
- `Complex.kummerM` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer`) and the reusable biconfluent Heun theory `SpecialFunctions.biconfluentHeun` (`PaperLib.Analysis.SpecialFunctions.BiconfluentHeun`) for analyticity, ODE verification, Kummer–Laguerre specialization, polynomial obstructions, and super-exponential growth bounds;
- `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `TimeOrientation`, and `pullbackDiffeomorph` (`PaperLib.Geometry.Lorentzian.*`, `TauCeti.Geometry.Manifold.*`) for smooth `(2+1)`-dimensional Lorentzian spacetime geometry.

### Scope Notes, Figures, and Notational Normalizations

- **Qualitative spectral figures (Figures 1–4)**: Figures 1–4 in `Gurses-PDM.tex` are numerical plots of the spectral branches $E_{n_r,\ell}$ of Eq. (21) versus the vorticity $\Omega$ and oscillator frequency $\eta$. Rather than reproducing plotted curves, `Papers.arxiv_2110_13833.EnergySpectrum` formally proves the underlying analytical and qualitative phenomena discussed in Section 2, Section 6, and the figure captions: unique positive and negative energy branches `energyPos` and `energyNeg`, flat-space degeneracies at $\Omega = 0$, strict level ordering in $n_r$ for fixed $\ell$, vorticity boosting and energy-gap shifts, strict monotonicity in $\eta$, continuity in $\Omega$, $\pm\ell$ inversion crossing at $\Omega = 0$, existence of a positive-$\Omega$ level crossing (`exists_energyPos_crossing_unconfined`), and exact asymptotic slopes and partial clustering as $\Omega \to \pm\infty$.
- **Maximal diffeomorphism domains (Sections 4 and 5)**:
  - In Section 4 (`gursesToGurses_pdm_l2_isospectral`), the radial transformation $\tilde{r}(r) = \sqrt{e_0 r^2 + 3c_0/\mu}$ ($e_0 > 0$) maps $(0, \infty)$ onto the strict half-line $(\sqrt{3c_0/\mu}, \infty)$ when $3c_0/\mu > 0$ (and onto $(0, \infty)$ when $3c_0/\mu = 0$), whereas when $3c_0/\mu < 0$ it maps $(\sqrt{-3c_0/(\mu e_0)}, \infty)$ onto $(0, \infty)$.
  - In Section 5 (`pseudoGurses_pdm_repaired_l2_isospectral`), the radial transformation $\tilde{r}(r) = ar + b/r$ ($a > 0$) maps $(\sqrt{-b/a}, \infty)$ onto $(0, \infty)$ when $b < 0$, and maps $(\sqrt{b/a}, \infty)$ onto $(2\sqrt{ab}, \infty)$ when $b \ge 0$.
- **Minor symbol normalizations**:
  - In Eq. (34) (`Gurses-PDM.tex:391`), the printed factor $f(r)^{-1/4}$ is normalized to $m(r)^{-1/4}$ (`wavefun_connection_eq`).
  - In Eqs. (30)–(32) and (46) (`Gurses-PDM.tex:361,369,375,501`), the printed symbol $\lambda$ is normalized to the shifted Cornell parameter $\tilde{\lambda}$ (`cornellTildeLambda`) of Eq. (16) and Eq. (29).
- **Substantive source discrepancies (`## Formalization Notes`)**: Two mathematical discrepancies in `arXiv:2110.13833v2` were identified during formalization and are documented with compiling genuine-carrier counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes):
  1. **Section 2, Eqs. (17), (19)–(21)**: Adopting $\gamma' = 4n_r + \alpha' + 2$ alone is not sufficient for $H_B$ to truncate to a polynomial or yield bounded/$L^2$ radial wave functions when $(A, B) \neq (0, 0)$ (`erratum1_counterexample_unbounded_not_l2`).
  2. **Section 5, Eq. (47)**: The printed potential $V_1(r)$ omits $+2mB / (a r + b / r)$ from Eq. (33), breaking ODE equivalence and isospectrality whenever $mB \neq 0$ (`pseudoGurses_literal_counterexample`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2110_13833.lean`](Papers/arxiv_2110_13833/) | Top-level export | Re-exports all five paper modules |
| [`Metrics.lean`](Papers/arxiv_2110_13833/Metrics.lean) | Sec. 2 Eqs. (1)–(4); Sec. 3 Eqs. (22), (25)–(28); Sec. 4 Eqs. (35)–(41); Sec. 5 Eqs. (44)–(45), (48) | `gursesGeneralMatrix`, `gursesMatrix`, `gursesInvMatrix`, `deformedGursesMatrix`, `deformedGursesMatrix_eq_pullback`, `gursesSpacetimeMetric`, `isLorentzianMetric_gursesSpacetimeMetric`, `gursesTimeOrientation`, `radialCoordDiffeomorph`, `spacetimeMetricMatrix_pullback_radialCoordDiffeomorph`, `gursesToGurses_classification`, `pseudoGurses_not_gursesToGurses` |
| [`KleinGordonOscillator.lean`](Papers/arxiv_2110_13833/KleinGordonOscillator.lean) | Sec. 2 Eqs. (5)–(16) | `coordDeriv`, `coordDeriv_comm`, `kgOscillatorOp`, `gursesExpandedKGOp`, `gursesKgOscillator_eq_expanded`, `separatedWavefun`, `gursesKgOscillator_separated_iff`, `radialHOEigenvalue`, `radialHOEigenfun`, `integral_radialHOEigenfun_mul`, `radialHOEigenvalue_eq_of_l2_solution`, `gursesKgOscillator_unconfined_exact_solution`, `cornellPotential`, `cornellRadialOp`, `radialKgOpReal_cornell_eq`, `gursesKgOscillator_cornell_separated_iff` |
| [`EnergySpectrum.lean`](Papers/arxiv_2110_13833/EnergySpectrum.lean) | Sec. 2 Eq. (21), Sec. 6, Figs. 1–4 | `energyEqResidual`, `energyEq`, `energyEq_zero_cornell_iff`, `existsUnique_pos_energyEq`, `existsUnique_neg_energyEq`, `energyPos`, `energyNeg`, `strictMono_energyPos_nr`, `energyPos_neg_ell_lt_of_mul_pos`, `energyGap_lt_of_eta_lt`, `continuous_energyPos_omega`, `energyPos_inversion_crossing`, `exists_energyPos_crossing_unconfined`, `tendsto_energyPos_div_omega_atTop`, `tendsto_energyPos_div_omega_atTop_zeroB` |
| [`CornellHeunAndSpectrum.lean`](Papers/arxiv_2110_13833/CornellHeunAndSpectrum.lean) | Sec. 2 Eqs. (17)–(21), Note 1 | `cornellHeunAlpha`, `cornellHeunBeta`, `cornellHeunGamma`, `cornellHeunDelta`, `cornellHeunRadial`, `cornellHeunRadial_ode`, `gursesKgOscillator_cornellHeun_sol`, `biconfluentHeun_zero_cornell_kummer`, `cornellHeunRadial_zero_cornell_eq_genLaguerre`, `gamma_alpha_relation_iff`, `cornellTildeLambda_eq_energyEq_iff`, `cornell_bhe_no_poly_zero_nr`, `erratum1_counterexample_unbounded_not_l2` |
| [`PdmIsospectrality.lean`](Papers/arxiv_2110_13833/PdmIsospectrality.lean) | Sec. 3 Eqs. (23)–(24), (29)–(34); Sec. 4 Eqs. (42)–(43); Sec. 5 Eqs. (46)–(47), Note 2 | `deformedKgOscillator_pullback_eq`, `pdmOperator`, `pdmVeff`, `liouvilleTransform`, `pdmOperator_liouvilleTransform`, `wavefun_connection_eq`, `pdmLiouvilleIsometry`, `gursesToGursesDiffeomorphPos`, `gursesToGursesDiffeomorphNeg`, `gursesToGurses_pdm_l2_isospectral`, `pseudoGursesDiffeomorphNeg`, `pseudoGursesDiffeomorphNonneg`, `pseudoGursesV1Literal`, `pseudoGursesV1Repaired`, `pseudoGurses_pdm_repaired_l2_isospectral`, `pseudoGurses_literal_counterexample` |
| `PaperLib.Analysis.SpecialFunctions.BiconfluentHeun` | Upstream special-function theory | `SpecialFunctions.biconfluentHeun`, `biconfluentHeun_ode`, `biconfluentHeun_zero_zero`, `kummerM_neg_nat_eq_genLaguerre`, `bhe_poly_deg_cond`, `bhe_const_cond`, `tendsto_exp_neg_mul_biconfluentHeun_atTop` |

## Verification

```bash
lake build PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
lake exe module-system Papers.arxiv_2110_13833 PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
lake exe axioms --module Papers.arxiv_2110_13833
lake exe axioms --module PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
```
