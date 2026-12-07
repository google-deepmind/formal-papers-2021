# Formalization of `arXiv:2105.13875`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Minimal excludant over partitions into distinct parts*
(`arXiv:2105.13875`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records statement discrepancies encountered in the compiled LaTeX source
`main.tex` of:

- Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
  *Minimal excludant over partitions into distinct parts*, `arXiv:2105.13875`
  (2021; published in *Int. J. Number Theory*, 2022).

### 1. Missing Stolz-Sector Hypothesis in Proposition 4.1 (``)

- **Location**: `main.tex`, Section 4.2, Proposition 4.1
  (``, lines 600–609).
- **Note**: Proposition 4.1 states Ingham's 1941 Tauberian theorem under only the
  real-axis asymptotic hypothesis
  $$A(e^{-t}) \sim \alpha\, t^{\beta} \exp(C / t) \quad (t \to 0^+)$$
  together with radius of convergence $1$ and weak monotonicity of the nonnegative real sequence
  $\{a(n)\}$. As stated without a uniform complex Stolz-sector hypothesis
  $A(e^{-z}) \sim \alpha\, z^{\beta} \exp(C / z)$ for $z \to 0$ in every sector
  $|\mathrm{Im}\, z| \le \Delta\,\mathrm{Re}\, z$ ($\Delta > 0$), the statement does not hold in
  full generality.
- **Counterexample**: The strictly increasing nonnegative sequence
  $R(n) = e^{2\lfloor\sqrt{n}\rfloor} + (1 - 2^{-n})$ (`Asymptotics.inghamCounterexample`) has
  power series with radius of convergence $1$ and satisfies the real-axis asymptotic
  $\sum_{n=0}^{\infty} R(n) e^{-n t} \sim (1 - e^{-2})\sqrt{\pi}\, t^{-3/2} e^{1/t}$ as
  $t \to 0^+$ ($\alpha = (1 - e^{-2})\sqrt{\pi}$, $\beta = -3/2$, $C = 1 > 0$), yet fails the
  claimed coefficient asymptotic $R(n) \sim \frac{1 - e^{-2}}{2} e^{2\sqrt{n}}$ as $n \to \infty$
  (along perfect squares $n = k^2$, the ratio exceeds $2$). This is formally verified in
  `Papers.arxiv_2105_13875.ingham_real_axis_counterexample`
  (`Papers/arxiv_2105_13875/Asymptotics.lean`).
- **Amended statement and impact on Theorem 2.2**: Adding the standard Stolz-sector uniformity
  hypothesis yields the valid Tauberian theorem
  `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv`
  (recalling `Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv`, with $\alpha > 0$, $C > 0$).
  Theorem 2.2 (``) itself holds unconditionally and is proved in
  `Papers.arxiv_2105_13875.isEquivalent_sigmaDMex` by applying the repaired Stolz-sector Tauberian
  theorem to the fixed-index distinct-part counts $p_d(n, i)$ together with the Dedekind-eta
  Stolz-sector asymptotics for $(-e^{-z}; e^{-z})_\infty$ and an exact combinatorial tail bound.

## Source & Attribution

- **Title**: *Minimal excludant over partitions into distinct parts*
- **Author(s)**: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji
- **Source**: https://arxiv.org/abs/2105.13875 (`arXiv:2105.13875v2`; published in *Int. J. Number
  Theory*, 2022)
- **Copyright**: Copyright © 2021 Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and
  Bibekananda Maji.
- **Source Paper License**: CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties, as set forth in
  Section 5 of CC BY 4.0.
- **Modifications**: The Lean 4 modules under `Papers/arxiv_2105_13875/` (together with
  `Papers/arxiv_2105_13875.lean`, and `README.md`) are an AI-generated formalization
  adapted from the source preprint. No endorsement by the original authors is implied.

## Scope

Every formalizable theorem, proposition, and corollary in the compiled LaTeX source
`main.tex` is formalized on Mathlib's canonical integer partition
type `Nat.Partition n` (`Nat.Partition.distincts n`), canonical minimal excludant
`Nat.Partition.mex`, infinite $q$-Pochhammer symbols `TauCeti.qPochhammerInf`, formal power series
`ℤ⟦X⟧`, and asymptotic equivalence `Asymptotics.IsEquivalent`. All declarations live inside
`namespace Papers.arxiv_2105_13875`, and all proofs rely exclusively on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Proposition 4.1 (``) in the paper states Ingham's 1941 Tauberian theorem using only
a real-axis hypothesis; we record a formally verified real-axis counterexample in
`Papers.arxiv_2105_13875.ingham_real_axis_counterexample` and prove Theorem 2.2
(``) unconditionally via the repaired Stolz-sector Tauberian theorem
`Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1–2: $\mathrm{mex}$, $\mathrm{moex}$, $\mathrm{maex}$, $\sigma_d\mathrm{mex}$, $a_d$, $\sigma_d\mathrm{moex}$, $\sigma_d\mathrm{maex}$ | `Papers/arxiv_2105_13875/Excludants.lean` | `Papers.arxiv_2105_13875.moex`, `Papers.arxiv_2105_13875.maex`, `Papers.arxiv_2105_13875.sigmaDMex`, `Papers.arxiv_2105_13875.oddMexDistinctCount`, `Papers.arxiv_2105_13875.sigmaDMoex`, `Papers.arxiv_2105_13875.sigmaDMaex`, `Papers.arxiv_2105_13875.distinctCountMexGt_eq`, `Papers.arxiv_2105_13875.sigmaDMex_eq_sum_distinctCountMexGt` |
| Section 4.3: $\mathrm{moex}$ and $\mathrm{maex}$ fiber decompositions | `Papers/arxiv_2105_13875/ExcludantBijections.lean` | `Papers.arxiv_2105_13875.distinctCountMoexEq_odd`, `Papers.arxiv_2105_13875.distinctCountMaexEq_eq` |
| Section 2 & 4: $\sigma(q)$, $\sigma^*(q)$, $U(n)$, telescoping and Chern identities | `Papers/arxiv_2105_13875/QSeriesIdentities.lean` | `Papers.arxiv_2105_13875.ramanujanSigma`, `Papers.arxiv_2105_13875.ramanujanSigmaStar`, `Papers.arxiv_2105_13875.uncuSeries`, `Papers.arxiv_2105_13875.uncuCoeff`, `Papers.arxiv_2105_13875.tsum_succ_mul_pow_tri_div_qPochhammer_eq_ramanujanSigma`, `Papers.arxiv_2105_13875.tsum_pow_tri_two_mul_div_qPochhammer_eq_alternating`, `Papers.arxiv_2105_13875.tsum_odd_mul_pow_sq_div_qPochhammer_eq`, `Papers.arxiv_2105_13875.tsum_pow_sq_div_qPochhammer_eq_tsum_neg_one_pow_mul_qPochhammer` |
| Section 3, Proposition 3.1 (``) | `Papers/arxiv_2105_13875/Monotonicity.lean` | `Papers.arxiv_2105_13875.sigmaDMex_lt_succ`, `Papers.arxiv_2105_13875.strictMonoOn_sigmaDMex`, `Papers.arxiv_2105_13875.sigmaDMex_six_eq_seven` |
| Section 2 & 4, Theorems 2.1, 2.3, 2.4, Corollary 2.5, Theorems 2.6, 2.7 | `Papers/arxiv_2105_13875/GeneratingFunctions.lean` | `Papers.arxiv_2105_13875.tsum_sigmaDMex_mul_pow`, `Papers.arxiv_2105_13875.uncuCoeff_nonneg`, `Papers.arxiv_2105_13875.uncuCoeff_eq_oddMexDistinctCount`, `Papers.arxiv_2105_13875.tsum_oddMexDistinctCount_mul_pow`, `Papers.arxiv_2105_13875.tsum_uncuCoeff_mul_pow`, `Papers.arxiv_2105_13875.uncuCoeff_pos_of_ne_one`, `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow`, `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_chern`, `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_sigmaStar`, `Papers.arxiv_2105_13875.tsum_sigmaDMaex_mul_pow` |
| Section 2 & 4.2, Theorem 2.2 (``), Proposition 4.1 (``) | `Papers/arxiv_2105_13875/Asymptotics.lean` | `Papers.arxiv_2105_13875.isEquivalent_sigmaDMex`, `Papers.arxiv_2105_13875.isEquivalent_card_distincts`, `Papers.arxiv_2105_13875.isEquivalent_distinctCountMinPartGt`, `Papers.arxiv_2105_13875.isEquivalent_distinctCountMexGt`, `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv`, `Papers.arxiv_2105_13875.ingham_real_axis_counterexample` |
| Umbrella export | `Papers/arxiv_2105_13875.lean` | Re-exports all six modules above |

## Building

```bash
lake build
```
