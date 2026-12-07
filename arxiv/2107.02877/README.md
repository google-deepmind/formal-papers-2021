# Effects of Fractional Derivatives in Epidemic Models (`arXiv:2107.02877`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti,
*Effects of fractional derivatives in epidemic models* (`arXiv:2107.02877`, 2021).

## Formalization Notes

Notes on typographical and mathematical discrepancies identified while formalizing
Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti,
*Effects of fractional derivatives in epidemic models* (`arXiv:2107.02877`,
`fract_SIS_BDLL.tex`).

1. **Fractional order domain $\alpha_1, \alpha_2 \in (0, 1]$ in Lemma 1, Lemma 2, and Theorem 1 (`fract_SIS_BDLL.tex`, lines 232, 260, 290)**:
   - *Source statement*: States $\alpha_1, \alpha_2 \in [0, 1]$, including $\alpha_i = 0$. At $\alpha_i = 0$, the Riemann–Liouville kernel $(t - s)^{\alpha_i - 1} / \Gamma(\alpha_i)$ is ill-posed and $G(T; 0, 0) = 1$, so the small-time invariance and existence bounds fail.
   - *Formalization*: `lemma1_invariance`, `lemma1_invariance_ac`, `exists_globalInvTime`, `lemma2_invariance`, `lemma2_invariance_ac`, `exists_localTime_eq_Test`, `theorem1_local_existence`, `theorem1_global_volterra`, and `theorem1_global_existence` restrict $\alpha_1, \alpha_2 \in (0, 1]$ (`Ioc 0 1`).

2. **Invariant rectangle upper bound in Lemma 2 (`fract_SIS_BDLL.tex`, Lemma 2, line 267)**:
   - *Source statement*: Defines $Q_{x_0, y_0} := [x_0 - \varepsilon y_0, x_0 + \varepsilon] \times [(1 - \varepsilon) y_0, (1 + \varepsilon) y_0]$, omitting the factor $y_0$ in the right endpoint $x_0 + \varepsilon y_0$ (whereas line 281 of the proof derives $\tilde x(t) \in (x_0 - \varepsilon y_0, x_0 + \varepsilon y_0)$).
   - *Formalization*: `localBox x₀ y₀ ε` uses `[x₀ - ε * y₀, x₀ + ε * y₀] × [(1 - ε) * y₀, (1 + ε) * y₀]` in `lemma2_invariance`.

3. **Gamma argument in Eq. (6) (`fract_SIS_BDLL.tex`, Theorem 1, line 293)**:
   - *Source statement*: Writes $\max\{ T^{\alpha_1}/\Gamma(\alpha_1), T^{\alpha_2}/\Gamma(\alpha_2) \} = G(T; \alpha_1, \alpha_2)$, using $\Gamma(\alpha_i)$ instead of $\Gamma(\alpha_i + 1)$ (whereas line 223 defines $G(t; \alpha_1, \alpha_2) := \max\{ t^{\alpha_i}/\Gamma(\alpha_i + 1) \mid i = 1, 2 \}$).
   - *Formalization*: `exists_localTime_eq_Test` and `theorem1_local_existence` use `caputoBoundG T α₁ α₂` with $\Gamma(\alpha_i + 1)$.

4. **History variable in the numerical update for $I^{n+1}$ (`fract_SIS_BDLL.tex`, Section 2.2, line 401)**:
   - *Source statement*: Writes $I^{n+1} = \sum_{j=0}^{n-1} C_{n,j} S^j + \Gamma(2 - \alpha_2) \Delta t^{\alpha_2} f_I(S^n, I^n)$, placing $S^j$ instead of $I^j$ inside the memory sum for $I^{n+1}$.
   - *Formalization*: `caputoSISNumStepI` sums `gigaCoeff α₂ n j * I j`, preserving total population when $\alpha_1 = \alpha_2$ (`caputoSISNumStep_total_const`).

5. **Initial compatibility condition in Theorem 2 (`fract_SIS_BDLL.tex`, lines 574–590)**:
   - *Source statement*: States equivalence between the Caputo–Fabrizio fractional integral system (Eq. (5)) and the reduced ODE (Eq. (11)) for arbitrary $S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$. Because any left-sided Caputo–Fabrizio derivative anchored at $t = 0$ satisfies ${}^{\mathrm{CF}} D_0^\alpha S(0) = 0$, the integral system requires $(\frac{\beta}{S_0 + I_0} S_0 - \gamma) I_0 = 0$ at $t = 0$.
   - *Formalization*: `theorem2_cf_equiv_differentiated` establishes unconditional equivalence with the differentiated ODE system (Eq. (12)), `caputoFabrizioDeriv_eq_of_reduced_sol` records the exact exponential compatibility defect when the initial flux is nonzero, and `theorem2_cf_equiv_of_compat` establishes equivalence with the Caputo–Fabrizio integral system under `cfFlux β γ S₀ I₀ = 0`.

6. **Positive initial infected population $I_0 > 0$ for endemic convergence in Proposition 1 (`fract_SIS_BDLL.tex`, line 683)**:
   - *Source statement*: States $I(t) \to E_\alpha(S_0, I_0)$ whenever $R > 1$ under $S_0, I_0 \ge 0$ (with $S_0 + I_0 > 0$). When $I_0 = 0$, $I(t) \equiv 0$ stays at the disease-free equilibrium rather than converging to $E_\alpha(S_0, 0) > 0$.
   - *Formalization*: `proposition1_endemic_convergence` assumes $I_0 > 0$.

7. **Subcritical limit of $S(t)$ in Proposition 1 (`fract_SIS_BDLL.tex`, line 688)**:
   - *Source statement*: When $R \le 1$, states $S(t) \to P_\alpha(S_0, I_0)$ as $t \to +\infty$, omitting the normalization denominator $M(\alpha)$ (whereas Proposition 2, line 702, gives $P_\alpha(S_0, I_0) / M(\alpha)$ for the subcritical limit of $N(t)$).
   - *Counterexample & repair*: `proposition1_disease_free_limit_ne_P_witness` (in `CaputoFabrizioEquilibria.lean`) constructs an explicit solution with $M(t) = 1 + t(1 - t)$, $\alpha = 1/2$, $\beta = 1/4$, $\gamma = 1/2$, $S_0 = 1$, $I_0 = 1$ (so $R = 1/2 \le 1$ and $M(1/2) = 5/4 > 1/2$) where $S(t) \to P_\alpha(1, 1) / M(1/2) \neq P_\alpha(1, 1)$. `proposition1_disease_free_convergence` proves convergence to $P_\alpha(S_0, I_0) / M(\alpha)$.

8. **Supercritical decreasing-branch limit and initial-slope condition for $N(t)$ in Proposition 2 (`fract_SIS_BDLL.tex`, lines 699, 702, & 710–734)**:
   - *Source statement*: First, at line 702, Proposition 2 states that if either $R > 1$ and $I_0 > E_\alpha(S_0, I_0)$ or $R \le 1$, then $N(t) \to P_\alpha(S_0, I_0) / M(\alpha)$; in the supercritical branch $R > 1$, $I_0 > E_\alpha(S_0, I_0)$, the true limit is $N_\alpha(S_0, I_0)$ (`proposition2_N_strictAnti_endemic`), whereas $P_\alpha(S_0, I_0) / M(\alpha)$ is the subcritical ($R \le 1$) limit (`proposition2_N_strictAnti_subcritical`). Second, at lines 699 and 710–734, Proposition 2 claims that whenever $R > 1$ and $I_0 \in (0, E_\alpha(S_0, I_0))$, the total population $N(t) = S(t) + I(t)$ is strictly increasing, arguing from an inaccurate formula for $1 + g_\alpha'(I_0)$ at lines 711–712. In fact, $N'(t) = (1 + g_\alpha'(I(t))) I'(t)$ has $I'(t) > 0$, while $g_\alpha$ is strictly convex (`deriv_deriv_cfMapG_pos`), so $N(t)$ is strictly increasing on $[0, \infty)$ if and only if $1 + g_\alpha'(I_0) \ge 0$, equivalently $(M(\alpha) - \alpha) + (1 - \alpha)\gamma + (1 - \alpha)\beta \frac{I_0 - S_0}{I_0 + S_0} \ge 0$. In addition, lines 719–730 omit factors of $M(\alpha)$ when $M(\alpha) \neq 1$.
   - *Counterexample & repair*: `proposition2_N_not_strictMono_witness` (in `CaputoFabrizioEquilibria.lean`) constructs the solution for $M \equiv 1$, $\alpha = 9/10$, $\beta = 2$, $\gamma = 1/10$, $S_0 = 99$, $I_0 = 1$, which satisfies all standing and Proposition 2 hypotheses ($R = 20 > 1$, $I_0 = 1 \in (0, E_\alpha(99, 1))$) yet has $N'(0) < 0$ and fails `StrictMonoOn (fun t ↦ S t + I t) (Ici 0)`. `proposition2_N_strictMono` proves strict monotonicity under the sharp condition $1 + g_\alpha'(I_0) \ge 0$, and `proposition2_N_strictAnti_endemic` proves convergence to $N_\alpha(S_0, I_0)$ when $R > 1$ and $I_0 > E_\alpha(S_0, I_0)$.

9. **Denominator and non-equilibrium condition in the inverse-problem formula (`fract_SIS_BDLL.tex`, Section 3.1, lines 758–759)**:
   - *Source statement*: For $M \equiv 1$, writes $\beta I_0 S_0$ instead of $\beta^2 I_0 S_0$ in the denominator of the formula reconstructing $\alpha$ from $N_\infty$, and states $\alpha = 1 \iff N_\infty = N_0$ unconditionally. When $(S_0, I_0)$ already lies on the endemic equilibrium $(\beta - \gamma) S_0 = \gamma I_0$, $N_\alpha(S_0, I_0) = N_0$ for every $\alpha \in [0, 1]$ and the denominator vanishes at $N_\infty = N_0$.
   - *Counterexample & repair*: `cfAsymptoticN_unit_eq_init_of_equilibrium_witness` (in `CaputoFabrizioEquilibria.lean`) verifies at $M \equiv 1$, $\alpha = 2/3$, $\beta = 2$, $\gamma = 1$, $S_0 = 1$, $I_0 = 1$ that $N_\alpha(1, 1) = 2 = N_0$ while $\alpha \neq 1$. `cfInverseAlpha`, `cfAsymptoticN_unit_eq_iff`, and `cfAsymptoticN_unit_eq_init_iff` incorporate the corrected $\beta^2 I_0 S_0$ term and the non-equilibrium hypothesis $(\beta - \gamma) S_0 \neq \gamma I_0$.

## Source & Attribution

- **Title**: *Effects of fractional derivatives in epidemic models*
- **Author(s)**: Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, Paola Loreti
- **Copyright**: Copyright © 2021 Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, Paola Loreti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02877 (`arXiv:2107.02877v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems in Sections 2 and 3 of the
main body of the preprint (`fract_SIS_BDLL.tex`) are
formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Supporting Caputo–Fabrizio fractional calculus identities (order-zero reduction, fundamental
differential identity, compatibility defect, ODE equivalence, and Losada–Nieto two-sided
inversion) are developed in `PaperLib.Analysis.FractionalCalculus.CaputoFabrizio` alongside
`PaperLib.Analysis.SpecialFunctions.RiemannLiouville` and
`PaperLib.Analysis.ODE.AutonomousFlow`. The qualitative simulation plots in Sections 2.2
and 3.2 (generated externally in MATLAB) are outside the theorem scope, while the discrete L1
quadrature scheme of Section 2.2 is formalized analytically in `CaputoInvariance`.

## Module Map

- [`Papers/arxiv-2107.02877/Defs.lean`](Papers/arxiv_2107_02877/Defs.lean): SIS interaction vector field
  $f(x, y) = (\gamma - \beta \frac{x}{x + y}) y$, kernel integral bound
  $G(t; \alpha_1, \alpha_2)$, global and local invariant boxes, Riemann–Liouville Volterra maps,
  Caputo and Caputo–Fabrizio solution predicates, and Caputo–Fabrizio reduction parameters
  ($B_\alpha, C_\alpha, P_\alpha, g_\alpha, E_\alpha, N_\alpha, R$).
- [`Papers/arxiv-2107.02877/CaputoInvariance.lean`](Papers/arxiv_2107_02877/CaputoInvariance.lean): box invariance for
  $\beta \le \gamma$ (`lemma1_invariance`, `lemma1_invariance_ac`, `exists_globalInvTime`) and
  $\beta > \gamma$ (`lemma2_invariance`, `lemma2_invariance_ac`), explicit local horizon
  $G(T; \alpha_1, \alpha_2) = \mathrm{localTimeTestTarget}\,\beta\,\gamma\,S_0\,I_0$
  (`exists_localTime_eq_Test`, `lemma2_invariance_at_testTime`), and positivity and
  partition-of-unity properties of the discrete L1 quadrature coefficients (`gigaCoeff_pos`,
  `sum_gigaCoeff_eq_one`, `caputoSISNumStep_total_const`).
- [`Papers/arxiv-2107.02877/CaputoVolterra.lean`](Papers/arxiv_2107_02877/CaputoVolterra.lean): Picard–Bielecki
  contraction fixed-point theorem (`exists_volterra_fixedPt_of_lipschitz`), interior
  shift-difference regularity (`caputoSISVolterra_shift_bound`), absolute continuity on compact
  intervals (`caputoSISVolterraSolOn_of_continuous`), and Bielecki uniqueness
  (`caputoSISVolterraSolOn_unique`, `caputoSISVolterraSol_unique`).
- [`Papers/arxiv-2107.02877/CaputoExistence.lean`](Papers/arxiv_2107_02877/CaputoExistence.lean): Volterra-to-Caputo
  differential equivalence (`isCaputoSISSolOn_of_volterra`, `isCaputoSISSolIci_of_volterra`),
  Theorem 1 local existence on $[0, T]$ for $0 < \gamma < \beta$ (`theorem1_local_existence`),
  Theorem 1 global existence on $[0, \infty)$ for $0 < \beta \le \gamma$
  (`theorem1_global_volterra`, `theorem1_global_existence`), and non-vacuity benchmarks
  (`theorem1_benchmark_witness`).
- [`Papers/arxiv-2107.02877/CaputoFabrizioReduction.lean`](Papers/arxiv_2107_02877/CaputoFabrizioReduction.lean):
  positivity of $P_\alpha(S_0, I_0)$ (`cfInvariantP_pos`), quadratic characterization and uniqueness
  of the nonnegative branch $g_\alpha$ (`cfQuadEq`, `cfMapG_implicit_eq`, `cfMapG_unique_nonneg`),
  $C^\infty$ smoothness and strict convexity of $g_\alpha$ (`contDiff_cfMapG`,
  `deriv_deriv_cfMapG_pos`, `strictMono_deriv_cfMapG`), equivalence of the differentiated and
  reduced Caputo–Fabrizio systems (`theorem2_cf_equiv_differentiated`,
  `theorem2_cf_equiv_of_compat`), and global forward well-posedness on $[0, \infty)$
  (`existsUnique_reducedCFSystemSolIci`, `reducedCFSystemSol_bounds`).
- [`Papers/arxiv-2107.02877/CaputoFabrizioEquilibria.lean`](Papers/arxiv_2107_02877/CaputoFabrizioEquilibria.lean):
  endemic and disease-free equilibria (`cfEndemicE_pos_iff`, `cfReducedField_eq_zero_iff`),
  global monotone convergence (`proposition1_endemic_convergence`,
  `proposition1_disease_free_convergence`), monotonicity and asymptotic limits of
  $N(t) = S(t) + I(t)$ (`proposition2_N_strictMono`, `proposition2_N_strictAnti_endemic`,
  `proposition2_N_strictAnti_subcritical`), inverse-problem recovery of $\alpha$ when
  $M \equiv 1$ (`cfInverseAlpha`, `cfAsymptoticN_unit_eq_iff`,
  `cfAsymptoticN_unit_eq_init_iff`), and non-vacuity / sharpness witnesses.

## Statement Correspondence

| Source item (`fract_SIS_BDLL.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2.1, Lemma 1 | `lemma1_invariance`, `lemma1_invariance_ac`, `exists_globalInvTime` |
| Section 2.1, Lemma 2 | `localEpsilon`, `lemma2_invariance`, `lemma2_invariance_ac` |
| Section 2.1, Theorem 1 (Eq. (6)) | `exists_localTime_eq_Test`, `theorem1_local_existence`, `theorem1_global_volterra`, `theorem1_global_existence` |
| Section 2.2, L1 discretization | `gigaG`, `gigaCoeff`, `gigaCoeff_pos`, `sum_gigaCoeff_eq_one`, `caputoSISNumStep_total_const` |
| Section 3.1, Theorem 2 | `cfInvariantP_pos`, `cfMapG_implicit_eq`, `cfMapG_unique_nonneg`, `theorem2_cf_equiv_differentiated`, `theorem2_cf_equiv_of_compat`, `existsUnique_reducedCFSystemSolIci` |
| Section 3.1, Proposition 1 | `cfEndemicE_pos_iff`, `cfReducedField_eq_zero_iff`, `proposition1_endemic_convergence`, `proposition1_disease_free_convergence` |
| Section 3.1, Proposition 2 | `deriv_deriv_cfMapG_pos`, `proposition2_N_strictMono`, `proposition2_N_strictAnti_endemic`, `proposition2_N_strictAnti_subcritical` |
| Section 3.1, Inverse-problem formula | `cfInverseAlpha`, `cfAsymptoticN_unit_eq_iff`, `cfAsymptoticN_unit_eq_init_iff` |

See `## Formalization Notes` for statement discrepancies identified during formalization.
