# Formalization of `arXiv:2103.09594`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Safari Mukeru, *Some applications of the
Menshov–Rademacher theorem* (`arXiv:2103.09594v1`, DOI: `10.5802/crmath.225`,
*Comptes Rendus. Mathématique*, published 2021-09-17).

## Source & Attribution

- **Title**: *Some applications of the Menshov-Rademacher theorem*
- **Author(s)**: Safari Mukeru
- **Copyright**: Copyright © 2021 Safari Mukeru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09594v1 (`arXiv:2103.09594v1`); DOI: https://doi.org/10.5802/crmath.225; *Comptes Rendus. Mathématique* (published 2021-09-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, Fourier-dimension consequences, and
counterexamples in `main.tex` are formalized inside
`namespace Papers.arxiv_2103_09594` and proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three minor source discrepancies (missing `b ≥ 0` in Corollaries 3 and 4, and the omitted
coefficient `a_n` in the conclusion of Theorem 2) are documented in
[Formalization Notes](#formalization-notes) with both formal counterexamples to the literal
statements and full proofs of the repaired theorems.

## Module Structure

- `Papers/arxiv_2103_09594/Defs.lean`: shared definitions (`partialSum`, `gramEntry`,
  `menshovWeight`, `trigPartialSum`, `circleMeasureFourier`, `circleFourierDim`) and basic
  API on canonical `Mathlib` carriers (`RCLike`, `MeasureTheory`, `AddCircle (1 : ℝ)`).
- `Papers/arxiv_2103_09594/MenshovRademacher.lean`: Lemma 1 (dyadic and general finite `L²`
  maximal inequalities) and Theorem 1 (generalized Menshov–Rademacher almost-sure
  convergence and sharp constant-`8` maximal `L²` inequality; Sections 2–3).
- `Papers/arxiv_2103_09594/ParticularCases.lean`: Corollary 1 (negatively correlated real
  variables), Corollary 2 (bounded weighted Gram operator on `lp (fun _ : ℕ+ ↦ ℝ) 2`, plus
  `b = 0` and `L²(𝕋)` specializations), the symmetric Schur test, repaired Corollary 3
  (power-law Gram decay), counterexample for `b < 0`, and non-vacuity witnesses
  (Section 4).
- `Papers/arxiv_2103_09594/TrigonometricSeries.lean`: two-sided trigonometric convergence,
  repaired Corollary 4, counterexample for `b < 0`, compact-support convergence,
  and Sobolev `H^p(𝕋)` convergence (`TauCeti.CircleSobolev p ℂ`) under `|μ̂(n)| ≤ K |n|^{-a}`
  (Section 5, part 1).
- `Papers/arxiv_2103_09594/CarlesonEndpoint.lean`: `p = 0` Carleson endpoint
  (`sobolev_ae_convergent_zero`) proving `μ ≪ haarAddCircle` and `μ`-a.e. convergence for
  `H⁰(𝕋) = L²(𝕋)` series whenever `∑ |μ̂(n)|^2 < ∞` (in particular `|μ̂(n)|^2 ≤ K |n|^{-β}`
  with `β > 1`).
- `Papers/arxiv_2103_09594/FourierDimension.lean`: Poisson and Riesz energy kernels,
  Beurling–Salem–Zygmund maximal inequality, `H^p(𝕋)` convergence (`0 ≤ p`) under the
  sharper squared decay `|μ̂(n)|^2 ≤ K |n|^{-β}` (`β > 1 - 2p`), and Fourier-dimension
  non-divergence theorems (Section 5, part 2).
- `Papers/arxiv_2103_09594/GaussianSeries.lean`: finite-index Sudakov–Fernique comparison
  for general centered Gaussian vectors, Lévy maximal inequalities (real and complex),
  maximal expectation bounds with exact constant `2` (Eq. (5)), Theorem 2 for real and complex
  centered Gaussian processes (`IsGaussianProcess`), literal-typo counterexample, and
  non-vacuity witness (Section 6).

## Main Result Map

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2103_09594.*`) |
|---|---|
| Lemma 1 (`main.tex:115-119`, unlabeled) | `lemma1_maximal_sq_le`, `maximal_sq_le_pow_two`, `maximal_sq_le_pow_two_sub_one` |
| Theorem 1 (`main.tex:106-111`, label: `Nderhe`) | `theorem1_unit_second_moment`, `theorem1_ae_convergent_and_maximal_bound`, `theorem1_lintegral_maximal_sq_le` |
| Corollary 1 (`main.tex:221-224`, label: `th02`) | `corollary1_negatively_correlated` |
| Corollary 2 (`main.tex:238-250`, Eq. (2), label: `VK1`) | `corollary2_bounded_weighted_gram`, `corollary2_bounded_gram`, `corollary2_circle_L2` |
| Schur test (`main.tex:270`) | `schur_test_bounded_operator` |
| Corollary 3 (`main.tex:267-269`, label: `Ferdinand`) | `corollary3_power_decay_gram`, `corollary3_unit_second_moment`, `counterexample_corollary3_neg_b` |
| Two-sided trig. criterion (`main.tex:282-284`) | `trig_series_ae_convergent_of_weighted_fourier` |
| Corollary 4 (`main.tex:286-292`, Eq. (3), label: `kaziba_enyanya`) | `corollary4_trig_series_ae_convergent`, `counterexample_corollary4_neg_b` |
| Support & `H^p(𝕋)` decay (`main.tex:293-294`) | `fourier_series_ae_convergent_on_support`, `sobolev_fourier_series_ae_convergent_of_decay`, `circleSobolev_fourier_series_ae_convergent_of_decay` |
| Fourier dimension & `|μ̂(n)|^2 ≤ K |n|^{-β}` (`main.tex:297-303`) | `sobolev_ae_convergent_zero`, `sobolev_maximal_lintegral_le`, `sobolev_fourier_series_ae_convergent_of_sq_decay`, `circleSobolev_fourier_series_ae_convergent_of_sq_decay`, `fourier_series_ae_convergent_of_fourierDim_gt`, `not_everywhere_divergent_of_fourierDim_gt`, `not_summable_of_everywhere_divergent_on_pos_fourierDim`, `sobolev_fourier_series_ae_convergent_of_fourierDim_gt` |
| Eq. (5) Gaussian maximal bound (`main.tex:315-316`, label: `smewqweq234`) | `sudakov_fernique_hasGaussianLaw`, `levy_maximal_integral_real`, `levy_maximal_integral_complex`, `gaussian_maximal_abs_le_real`, `gaussian_maximal_norm_le_complex` |
| Theorem 2 (`main.tex:307-312`, Eq. (4), label: `Kaziba_enyanya`) | `theorem2_gaussian_ae_convergent_real`, `theorem2_gaussian_ae_convergent_complex`, `counterexample_theorem2_missing_coeff` |

## Formalization Notes

Source: Safari Mukeru, *Some applications of the Menshov–Rademacher theorem*,
`arXiv:2103.09594v1` (DOI: `10.5802/crmath.225`, *Comptes Rendus. Mathématique*, 2021-09-17).

- **Beurling–Salem–Zygmund `p = 0` endpoint (`main.tex:302-303`)**: Both
  `sobolev_fourier_series_ae_convergent_of_sq_decay` and
  `circleSobolev_fourier_series_ae_convergent_of_sq_decay` hold for all `0 ≤ p` (`main.tex:93`
  states `0 ≤ p ≤ 1/2`): `0 < p < 1/2` uses the Riesz-energy maximal inequality
  (`sobolev_maximal_lintegral_le`), `p ≥ 1/2` reduces to `0 < p < 1/2` or absolute summability,
  and the `p = 0` Carleson endpoint (`β > 1`) is proved via `μ ≪ haarAddCircle` and
  Carleson's `L²` theorem in `Papers/arxiv_2103_09594/CarlesonEndpoint.lean` under standard
  Lean axioms.
- **Exact constant `2` for Eq. (5) (`main.tex:315-316`, label: `smewqweq234`)**: Both
  `gaussian_maximal_abs_le_real` and `gaussian_maximal_norm_le_complex` achieve the exact
  source constant `2` (for general, not necessarily circular, centered complex Gaussian
  processes as well as real ones), obtained by bounding `𝔼[max_k |Re S_k|² + max_k |Im S_k|²]`
  via the `L²` Lévy maximal inequality (`levy_maximal_sq_le_of_prob`).

The following discrepancies were identified in the compiled LaTeX source
(`main.tex`). Each is a minor, locally repairable
discrepancy: we formalize both a counterexample to the literal statement under standard
Lean axioms and a complete proof of the sharp repaired statement.

### 1. Missing nonnegativity condition `b ≥ 0` in Corollary 3 (`main.tex:267-269`)

- **Literal statement (`main.tex:267-269`, `arXiv:2103.09594v1`)**: Corollary 3
  assumes `|γ(n, m)| ≤ K |n - m|^{-a}` for constants `K > 0` and
  `a ≥ 0`, and concludes that if there exists `b > (1 - a) / 2` with
  `∑_{n=1}^∞ |a_n|^2 n^{2b} log_2^2(n+1) < ∞` (written `log_n^2(n+1)` as a typographical
  slip for `log_2^2(n+1)`), then `∑_{n=1}^∞ a_n X_n` converges almost surely.
- **Discrepancy**: When `a > 1`, the inequality `b > (1 - a) / 2` permits `b < 0`, for
  which the diagonal entries `β_{n,n} = |γ(n,n)| n^{-2b} = n^{-2b}` grow unboundedly and
  Corollary 2 (which requires `b ≥ 0`) does not apply. Indeed, on `(AddCircle 1, haarAddCircle)`
  with `X_n(t) = e^{2π i n t}` (which satisfies `𝔼[|X_n|^2] = 1` and `γ(n, m) = 0` for
  `n ≠ m`), `a_n = 1`, `K = 1`, `a = 4`, and `b = -1 > (1 - 4)/2 = -3/2`, the weighted sum
  `∑_{n=1}^∞ n^{-2} log_2^2(n+1)` converges, while `∑_{n=1}^∞ e^{2π i n t}` diverges at
  every point `t ∈ 𝕋`.
- **Formal disproof**: `Papers.arxiv_2103_09594.counterexample_corollary3_neg_b`
  (`Papers/arxiv_2103_09594/ParticularCases.lean`).
- **Repair**: Adding the hypothesis `0 ≤ b` (matching Corollary 2, `main.tex:239`) together
  with bounded second moments (`‖γ(n, n)‖ ≤ D`, automatic under the standing hypothesis
  `𝔼[|X_n|^2] = 1`) yields the repaired theorems
  `Papers.arxiv_2103_09594.corollary3_power_decay_gram` and
  `Papers.arxiv_2103_09594.corollary3_unit_second_moment`.

### 2. Missing nonnegativity condition `b ≥ 0` in Corollary 4 (`main.tex:286-292`)

- **Literal statement (`main.tex:286-292`, `arXiv:2103.09594v1`)**: Corollary 4
  assumes Eq. (3) (`|μ̂(n)| ≤ K |n|^{-a}` for all `n ≠ 0` with `K > 0`
  and `a ≥ 0`), and concludes that if there exists `b > (1 - a) / 2` such that
  `∑_{n ∈ ℤ} |a_n|^2 |n|^{2b} log_2^2(|n|+1) < ∞`, then `∑_{n ∈ ℤ} a_n e^{2π i n t}`
  converges `μ`-almost everywhere.
- **Discrepancy**: As in Corollary 3, when `a > 1` the condition `b > (1 - a) / 2` allows
  `b < 0`. Taking `μ = haarAddCircle` (so `μ̂(n) = 0` for all `n ≠ 0`), `K = 1`, `a = 4`,
  `b = -1 > -3/2`, and `a_n = 1` for `n > 0` (`a_n = 0` for `n ≤ 0`), all literal
  hypotheses hold while `∑_{n=-N}^N a_n e^{2π i n t}` diverges for every `t ∈ 𝕋`.
- **Formal disproof**: `Papers.arxiv_2103_09594.counterexample_corollary4_neg_b`
  (`Papers/arxiv_2103_09594/TrigonometricSeries.lean`).
- **Repair**: Adding `0 ≤ b` restores the theorem cleanly in
  `Papers.arxiv_2103_09594.corollary4_trig_series_ae_convergent`, from which the
  linear-decay Section 5 compact-support and Sobolev `H^p(𝕋)` consequences
  (`main.tex:293-294`, which restrict to `0 ≤ a ≤ 1`, where `(1 - a) / 2 ≥ 0` forces
  `b > 0`) follow directly in `Papers/arxiv_2103_09594/TrigonometricSeries.lean`. By
  contrast, the sharper squared-decay (`|μ̂(n)|^2 ≤ K |n|^{-β}`, `β > 1 - 2p`) and
  Fourier-dimension theorems (`main.tex:297-303`) cannot be obtained at the sharp exponent
  from Corollary 4 alone; they are proved independently via Beurling–Salem–Zygmund
  Riesz-energy and weighted Dirichlet kernels (`0 < p`) and Carleson's `L²` theorem (`p = 0`)
  in `Papers/arxiv_2103_09594/FourierDimension.lean` and
  `Papers/arxiv_2103_09594/CarlesonEndpoint.lean`.

### 3. Omitted coefficients `a_n` in the conclusion of Theorem 2 (`main.tex:307-312`)

- **Literal statement (`main.tex:307-312`, `arXiv:2103.09594v1`)**: Theorem 2 assumes a
  sequence of scalars `(a_n)` and zero-mean Gaussian random variables `(X_n)` satisfying
  Eq. (4) (`∑_{n,m=1}^∞ |a_n| |a_m| |𝔼[X_n \overline{X_m}]| < ∞`), and writes the
  conclusion as "the series `∑_{n=1}^∞ X_n` converges almost surely" (line 311), omitting
  the factors `a_n` (compare the introduction at `main.tex:95`, which states
  `∑_{n=1}^∞ a_n X_n`, and the proof at `main.tex:313-342`, which absorbs `a_n` into
  `X_n`).
- **Discrepancy**: Taking `a_n = 0` for all `n` and `(X_n)` i.i.d. standard Gaussian
  `N(0, 1)`, the weighted double sum is identically `0 < ∞`, while `∑_{n=1}^∞ X_n` fails
  to converge almost surely.
- **Formal disproof**: `Papers.arxiv_2103_09594.counterexample_theorem2_missing_coeff`
  (`Papers/arxiv_2103_09594/GaussianSeries.lean`).
- **Repair**: Restoring the intended weighted series `∑_{n=1}^∞ a_n X_n` (as announced in
  the introduction, `main.tex:95`) yields the proved theorems
  `Papers.arxiv_2103_09594.theorem2_gaussian_ae_convergent_real` and
  `Papers.arxiv_2103_09594.theorem2_gaussian_ae_convergent_complex`.

*(Note: In `main.tex:242, 247, 268`, the source writes `log_n^2(n+1)` as a typographical
misprint for `log_2^2(n+1)`, as confirmed by the summary at `main.tex:93`, the proof at
`main.tex:255`, and Corollary 4 at `main.tex:291`; our formalization uses `Real.logb 2`
throughout.)*
