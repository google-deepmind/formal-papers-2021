# On Zeroes and Poles of Helson Zeta Functions (`arXiv:2106.15949`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. Bochkov and R. Romanov, *On zeroes and poles of Helson zeta functions*,
`arXiv:2106.15949` (*Journal of Functional Analysis*, 2022, DOI
`10.1016/j.jfa.2022.109398`).

## Scope

This formalization covers **all results proved in the compiled source**
(`main.tex`, lines 1–192 up to `\end{document}`): Theorem 2
(parts 1 and 2), Lemma 1 (both the $21/40$ branch and the $1/2$ Riemann Hypothesis branch),
Lemma 2, Lemma 3 (both finite-distance non-accumulation and the general off-line case), the Euler
product and logarithmic-derivative reduction, and the auxiliary rational-function construction.
Theorem 1 in the paper's introduction is K. Seip's cited motivating result (`[S, Theorem 1.4]`)
rather than a theorem proved in this paper.

The $21/40$ strip results (`theorem2_unconditional` and `lemma1_unconditional`) use standard Lean
axioms plus the published Baker–Harman–Pintz short-interval prime density `megatheorem`
(`PaperLib.Nat.baker_harman_pintz_short_interval_primes`). The $1/2$ critical-strip results
(`theorem2_rh` and `lemma1_rh`) are unconditionalized from their explicit-hypothesis companions
(`theorem2_of_rh` and `lemma1_of_rh`) via the registered Riemann Hypothesis `megatheorem`
(`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). All remaining declarations (`theorem2_of_rh`, `lemma1_of_rh`,
`exists_mellin_representation`, `exists_meromorphic_prescribed_poles`,
`exists_meromorphic_prescribed_poles_offLine`, `EulerProduct`, `RiemannHypothesisPrimes`,
`PrimeApproximationEngine`, `LogDerivIntegration`, and all joint non-vacuity witnesses) use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `RiemannHypothesis`
passed as an explicit binder in `theorem2_of_rh` and `lemma1_of_rh`.

## Conditional Axiom Dependencies (RH / GRH)

- `Papers.arxiv_2106_15949.theorem2_rh` (unconditionalized from `Papers.arxiv_2106_15949.theorem2_of_rh` via `RH`) — Theorem 2, part 2 (`main.tex:60`): `"If RH holds then for any disjoint multisets $  Z$ and $  P $ in the strip $ 1/2 < \Re s<1$ having no accumulation points off the line $ \Re s = 1/2 $"`
- `Papers.arxiv_2106_15949.lemma1_rh` (unconditionalized from `Papers.arxiv_2106_15949.lemma1_of_rh` via `RH`) — Lemma 1 (`main.tex:98`): `"to the halfplane $ \Re s > 1/2 $ if the RH holds."`

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2106_15949` across the modules below:

| Module | Paper correspondence | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_15949/Defs.lean` | Preliminaries, eq. (1) (L34–38, L53–61, L75–78, L151–164) | `IsHelsonCharacter`, `helsonCharacterOfPrimeValues`, `helsonZeta`, `primeLogSeries`, `primePowerTail`, `rightHalfPlane`, `verticalStrip`, `HasNoAccPtOffLine`, `HasNoFiniteAccPt`, `HasSimplePolesWithResidues`, `HasPrescribedZerosAndPoles` |
| `Papers/arxiv_2106_15949/EulerProduct.lean` | Euler product & log-derivative reduction (L34–38, L75–78) | `IsHelsonCharacter.analyticOnNhd_helsonZeta`, `helsonZeta_hasProd_euler`, `helsonZeta_ne_zero`, `analyticOnNhd_primePowerTail`, `deriv_helsonZeta_div_eq` |
| `Papers/arxiv_2106_15949/MellinRepresentation.lean` | Lemma 2 (L133–142) | `exists_mellin_representation` |
| `Papers/arxiv_2106_15949/MeromorphicConstruction.lean` | Auxiliary $g_{z_0}$ & Lemma 3 + off-line case (L151–174) | `auxRat`, `exists_auxRat_bounds`, `exists_meromorphic_prescribed_poles_offLine`, `exists_meromorphic_prescribed_poles` |
| `Papers/arxiv_2106_15949/RiemannHypothesisPrimes.lean` | RH short-interval prime input (L123) | `exists_abs_psi_sub_le_of_riemannHypothesis`, `exists_abs_theta_sub_le_of_riemannHypothesis`, `exists_sum_log_primes_Ioc_sqrt_log_sq_of_riemannHypothesis` |
| `Papers/arxiv_2106_15949/PrimeApproximationEngine.lean` | Greedy subset, alternating extension & Abel summation (L101–122) | `exists_subset_abs_sub_sum_le`, `norm_sum_unused_primes_le`, `analyticOnNhd_mellin_of_bound`, `abel_integral_part`, `abel_prime_part` |
| `Papers/arxiv_2106_15949/PrimeApproximation.lean` | Lemma 1 (L94–124) | `lemma1_unconditional`, `lemma1_of_rh`, `lemma1_rh` |
| `Papers/arxiv_2106_15949/LogDerivIntegration.lean` | Integration of meromorphic log-derivative (L75–78) | `exists_meromorphic_primitive_of_logDeriv` |
| `Papers/arxiv_2106_15949/MainTheorem.lean` | Theorem 2, parts 1 & 2 (L57–61) + non-vacuity | `theorem2_unconditional`, `theorem2_of_rh`, `theorem2_rh`, `theorem2_unconditional_hypotheses_inhabited`, `theorem2_rh_hypotheses_inhabited` |

### Reusable `PaperLib` prerequisites

- `PaperLib/NumberTheory/Analytic/ShortIntervalDensity.lean`: `Nat.HasShortIntervalPrimeDensity`,
  unconditional $\theta = 1$ base case, sharpness counterexamples ($\theta \le 0$ and $\theta > 1$),
  and backward-to-forward short-interval transfer inequalities (all under standard Lean axioms).
- `PaperLib/NumberTheory/Analytic/BakerHarmanPintz.lean`: `@[megatheorem_corollary]` bridge
  `Nat.hasShortIntervalPrimeDensity_twentyOne_fortieths` from
  `PaperLib.Nat.baker_harman_pintz_short_interval_primes` (`PaperLib.NumberTheory.Sieve.ShortIntervalPrimes`)
  and forward-interval prime-density and Chebyshev $\vartheta$ corollaries at $\theta = 21/40$.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On zeroes and poles of Helson zeta functions*
- **Author(s)**: I. Bochkov, R. Romanov
- **Copyright**: Copyright © 2022 I. Bochkov, R. Romanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15949v1 (`arXiv:2106.15949v1`); DOI: https://doi.org/10.1016/j.jfa.2022.109398; *Journal of Functional Analysis* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
