# A New Discrete Distribution Arising from a Generalised Random Game and Its Asymptotic Properties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Rudolf Frühwirth, Roman Malina, Winfried Mitaroff
- **Source**: `arXiv:2102.03030v2` (`FMM_AJPS_Final.tex`)
- **Published Reference**: *Asian Journal of Probability and Statistics*, 11(3): 11–20, 2021; Article no. AJPAS.66228 (`DOI: 10.9734/AJPAS/2021/v11i330267`)
- **Umbrella Module**: `Papers.arxiv_2102_03030` ([`Papers/arxiv_2102_03030.lean`](Papers/arxiv_2102_03030/))

## Scope

Complete Lean 4 formalization of all definitions, recursions, mode and unimodality characterizations, exact expectations, variances, asymptotic expansions, and weak convergence results in `arXiv:2102.03030v2`, proved unconditionally under standard Lean axioms.

## Formalization Notes

None.

## Module Map

| Source Section | Formalized Results | Lean Module |
| :--- | :--- | :--- |
| Section 1 (``), Eq. (1.1) | Classical 6-sided Mlynar puzzle, exact PMF values `p_{1,6}, ..., p_{6,6}`, exact expectation `899 / 324`, `< 10⁻⁵` agreement with `2.7747`, and canonical product witness | [`HyperDieGame.lean`](Papers/arxiv_2102_03030/HyperDieGame.lean) |
| Section 2 (``), Eqs. (2.1)–(2.4) | Generalized `n`-sided hyper-die stopping time `τ`, early-stop and terminal-round rules, natural-filtration stopping-time property, canonical infinite product realization `ℕ → Fin n`, recursive/product/factorial PMF `p_{k,n}`, and normalization | [`HyperDieGame.lean`](Papers/arxiv_2102_03030/HyperDieGame.lean) |
| Section 2 (``), Eqs. (2.5)–(2.7) | Cumulative distribution function `P_n(x)`, consecutive ratio `φ_{k,n}`, strict anti-monotonicity, closed-form mode `m = ⌊1/2 + √(1/4 + n)⌋₊` as greatest index with `φ_{k,n} ≥ 1`, unimodality, double-mode criterion `n = (m - 1)m` vs unique mode, and `n = 6, 25` examples | [`Unimodality.lean`](Papers/arxiv_2102_03030/Unimodality.lean) |
| Section 2 (``), Eqs. (2.8)–(2.9); Section 3 (``), Conjecture 3.1; Section 4 (``), Propositions 4.1–4.2 | Expected gain `g(n) = 𝔼[G_n]`, tail probabilities `P_{k,n}`, Abel summation identity, exact representation `g(n) = Q(n) = e^n n^{-n} Γ(n + 1, n) - 1`, leading equivalence `g(n) ~ √(πn / 2)` and three-term expansion of `g(n)`, two-term expansion and `~` equivalence `h(n) = √(π / 2) - 1 / (3√n) + O(1 / n)`, limit `h(n) → √(π / 2)` (both measure and stopping-time expectation), and discrepancy rate `√n · Δ(n) → 1 / 3` | [`ExpectedGain.lean`](Papers/arxiv_2102_03030/ExpectedGain.lean) |
| Section 5 (``), Propositions 5.1–5.3 | Second moment `𝔼[G_n²] = 2n - 𝔼[G_n]`, variance `Var[G_n] = 2n - 𝔼[G_n] - 𝔼[G_n]²`, scaled variance `v(n) = 2 - π / 2 - √(π / (18n)) + O(1 / n)` and `~` equivalence, limit `v(n) → 2 - π / 2` (including stopping-time variance and Rayleigh moment match), scaled CDF `Q_n(x)` convergence, and weak convergence in `ProbabilityMeasure ℝ` of `H_n = G_n / √n` to the unit-scale Rayleigh distribution | [`RayleighConvergence.lean`](Papers/arxiv_2102_03030/RayleighConvergence.lean) |

## Supporting Mathematical Libraries

- `PaperLib.Analysis.SpecialFunctions.DiagonalIncompleteGamma` ([`DiagonalIncompleteGamma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/DiagonalIncompleteGamma.lean)): shifted Laplace integral representation and three-term large-argument asymptotic expansion of `Γ(x + 1, x)` together with Ramanujan's `Q`-function.
- `PaperLib.Probability.Distributions.Rayleigh` ([`Rayleigh.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/Rayleigh.lean)): the one-parameter Rayleigh distribution `ProbabilityTheory.rayleighMeasure σ`, its cumulative distribution function, moments, mean, variance, and unique mode.

## Source & Attribution

- **Title**: *A new discrete distribution arising from a generalised random game and its asymptotic properties*
- **Author(s)**: Rudolf Frühwirth, Roman Malina, Winfried Mitaroff
- **Copyright**: `© 2021 R. Frühwirth, R. Malina and W. Mitaroff.`
- **Source**: <https://arxiv.org/abs/2102.03030> (`arXiv:2102.03030v2`); DOI: <https://doi.org/10.9734/AJPAS/2021/v11i330267>; *Asian Journal of Probability and Statistics*, 11(3): 11–20, 2021; Article no. AJPAS.66228
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>; article text also carries CC BY 2.0 <http://creativecommons.org/licenses/by/2.0>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
