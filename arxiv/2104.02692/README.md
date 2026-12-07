# Exact Limit Theorems for Restricted Integer Partitions (`arxiv-2104.02692`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of:

> Asaf Cohen Antonir and Asaf Shapira, *Exact Limit Theorems for Restricted Integer Partitions*,
> `arXiv:2104.02692v1` (`main.tex`, DOI:
> https://doi.org/10.1016/j.aim.2022.108554).

## Source & Attribution

- **Title**: *Exact limit theorems for restricted integer partitions*
- **Author(s)**: Asaf Cohen Antonir, Asaf Shapira
- **Copyright**: Copyright © 2022 Asaf Cohen Antonir, Asaf Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02692 (`arXiv:2104.02692v1`); DOI: https://doi.org/10.1016/j.aim.2022.108554; Advances in Mathematics (Rank #18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a subset $A \subseteq \mathbb{N}$, let $p_A(n)$ (`Nat.Partition.restrictedCount A n`) count the
integer partitions of $n$ whose parts all belong to $A$, and let $p(n)$
(`Fintype.card (Nat.Partition n)`) denote Euler's partition function. Erdős (1942) showed that if
$\gcd(A) = 1$ and $A$ has natural density $\alpha > 0$, then
$\lim_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)} = 1$. Nathanson (2000)
proved that if $\gcd(A) = 1$, $\underline{d}(A) = \alpha > 0$, and $\overline{d}(A) = \beta > 0$,
then
$$\liminf_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)} \ge 1
  \qquad\text{and}\qquad
  \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)} \le 1,$$
and asked whether equality characterizes lower and upper densities. Cohen and Shapira answer both
questions negatively and determine the exact extremal constants as $\alpha, \beta \to 0^+$:

- **Upper-density exact limit theorem (``)**:
  $$\inf_{\gcd(A) = 1,\; \overline{d}(A) = \beta}
    \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)}
    = \frac{\sqrt{6}\log 2}{\pi} + o_\beta(1) \qquad (\beta \to 0^+),$$
  which is strictly less than $1$ for all sufficiently small $\beta > 0$ (since
  $\frac{\sqrt{6}\log 2}{\pi} \approx 0.5404 < 1$, proved explicitly for all $0 < \beta \le 2 / 3$).
- **Lower-density exact limit theorem (``)**:
  $$\sup_{\gcd(A) = 1,\; \underline{d}(A) = \alpha}
    \liminf_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)}
    = \bigl(1 \pm o_\alpha(1)\bigr)\frac{\sqrt{6}}{\pi}\log(1 / \alpha) \qquad (\alpha \to 0^+),$$
  which diverges to $+\infty$ as $\alpha \to 0^+$ and exceeds $1$ for all sufficiently small
  $\alpha > 0$.

## Architecture & Canonical Carrier Reuse

- **`Mathlib` and `TauCeti` Foundations**:
  - `Nat.Partition`, `Nat.Partition.restricted`, `Nat.Partition.conjugate`
    (`Mathlib.Combinatorics.Enumerative.Partition.Basic`,
    `TauCeti.Combinatorics.Enumerative.Partition.Conjugate`)
  - `Nat.setGcd` (`Mathlib.NumberTheory.FrobeniusNumber`)
  - `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`)
  - `TauCeti.Probability.geometricMeasure` (`TauCeti.Probability.Distributions.Geometric.Basic`)
- **Reusable `PaperLib` Infrastructure**:
  - `Dynamics.upperNaturalDensity` (`PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`)
  - `ProbabilityTheory.lowerAsymptoticDensity`, `ProbabilityTheory.HasAsymptoticDensity`
    (`PaperLib.Combinatorics.Additive.ProgressionDensity`)
  - `Nat.frobeniusConductor` (`PaperLib.NumberTheory.Diophantine.FrobeniusThreshold`)
  - `Real.div_pow_le_choose`, `Real.choose_le_exp_mul_binEntropy`
    (`PaperLib.Combinatorics.Enumerative.BinomialAsymptotics`)
  - `Nat.Partition.boltzmannZ`, `Nat.Partition.boltzmannMeasure`, `Nat.Partition.boltzmannMean`,
    `Nat.Partition.boltzmannVar` (`PaperLib.Combinatorics.Partition.{Boltzmann,SaddlePoint}`)
  - `PaperLib.Combinatorics.Partition.LogAsymptotic`: partition monotonicity, explicit
    Hardy–Ramanujan upper bound $p(n) \le \exp(\pi \sqrt{2n / 3})$, and weak Hardy–Ramanujan
    asymptotic $\log p(n) \sim \pi \sqrt{2n / 3}$ (including floor-scaled corollaries).
  - `PaperLib.Combinatorics.Partition.Restricted`: `Nat.Partition.restrictedCount`,
    `Nat.Partition.exactPartsCount`, disjoint convolutions, fixed-length binomial sandwiches,
    Ferrers conjugation bridge, initial-segment extremality
    $p_A(n) \le p_{\{1, \dots, |A|\}}(n)$, and uniform + pointwise quantitative Szekeres and
    Dixmier–Nicolas theorems.
- **Paper Modules (`Papers/arxiv_2104_02692/`, `namespace Papers.arxiv_2104_02692`)**:
  - `Defs.lean`: definitions and basic API for the Section 2 doubly-exponential extremal set
    (`lowerExtremalScale`, `lowerExtremalBlock`, `lowerExtremalSet`) and Section 3 tower-exponential
    extremal set (`upperExtremalScale`, `upperExtremalBlock`, `upperExtremalSet`).
  - `DensityTransfer.lean`: set coprimality & finite coprime patch extraction, lower-density
    attaining subsequences, and `limsup`/`liminf` ratio-transfer lemmas along $\log p(\lfloor c n \rfloor)$.
  - `ExtremalSets.lean`: exact lower/upper asymptotic densities and finite-prefix block truncations
    for `lowerExtremalSet` and `upperExtremalSet`.
  - `AbelComparison.lean` & `RestrictedBoltzmann.lean`: boundedness guards, Frobenius eventual
    positivity, Abel summation comparison, restricted Boltzmann generating series $Z_A(t)$,
    complementary factorization $Z(t) = Z_A(t) Z_{A^c}(t)$, $L^2$ moments, continuity of the
    restricted mean, and Chebyshev concentration window.
  - `Nathanson.lean`: $\sqrt{n}$-normalized bounds (for all $\alpha, \beta \in [0, 1]$),
    Nathanson's Theorem (``, for $\alpha, \beta > 0$), and Erdős's Theorem
    (`\eqref{eqErdos1}`).
  - `LowerBoundBridge.lean` & `LowerBound.lean`: Section 2 preliminary recalls (using $k$ positive
    parts `Nat.Partition.exactPartsCount k n` for $p_k(n)$ as in `main.tex:183,386,400`), two-sided
    Dixmier–Nicolas sandwich (``), bridge-interval bound (``),
    Lemma 2.8 (``), Theorem 1.3
    (``), and negative resolution of Nathanson's lower-density question.
  - `PigeonholeBound.lean` & `UpperBound.lean`: counterexamples and sharp non-asymptotic +
    $o_n(1)$ repairs for ``, Lemma 3.2 (``),
    Theorem 1.2 (``), and negative resolution of Nathanson's upper-density
    question.
  - Umbrella: `Papers/arxiv_2104_02692.lean` (`'Papers.arxiv_2104_02692'`).

## Source-to-Lean Correspondence

| Informal Source (`main.tex`) | Lean Module | Primary Declaration(s) |
| :--- | :--- | :--- |
| `\eqref{equation - Hardy Ramanujan}` (log form, l. 192) | `PaperLib.Combinatorics.Partition.LogAsymptotic`, `Papers.arxiv_2104_02692.DensityTransfer` | `Nat.Partition.tendsto_log_card_partition_div_sqrt`, `Papers.arxiv_2104_02692.tendsto_log_card_partition_floor_mul_div` |
| `\eqref{eqErdos1}` (Erdős, l. 206) | `Papers.arxiv_2104_02692.Nathanson` | `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_sqrt`, `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_log_partition` |
| Theorem (``, l. 220) | `Papers.arxiv_2104_02692.Nathanson` | `Papers.arxiv_2104_02692.nathanson_liminf_and_limsup_bounds`, `Papers.arxiv_2104_02692.le_liminf_log_restrictedCount_div_sqrt`, `Papers.arxiv_2104_02692.limsup_log_restrictedCount_div_sqrt_le` |
| Theorem (``, `\eqref{eqTheo1}`, `\eqref{eqTheo2}`, l. 238) | `Papers.arxiv_2104_02692.UpperBound` | `Papers.arxiv_2104_02692.exact_limit_theorem_upperDensity`, `Papers.arxiv_2104_02692.limsup_log_restrictedCount_upperExtremalSet_le`, `Papers.arxiv_2104_02692.le_limsup_log_restrictedCount_of_upperNaturalDensity`, `Papers.arxiv_2104_02692.exists_upperDensity_limsup_lt_one` |
| Theorem (``, `\eqref{eqTheo3}`, `\eqref{eqTheo4}`, l. 252) | `Papers.arxiv_2104_02692.LowerBound` | `Papers.arxiv_2104_02692.exact_limit_theorem_lowerDensity`, `Papers.arxiv_2104_02692.exists_set_lowerDensity_liminf_ge`, `Papers.arxiv_2104_02692.exists_err_liminf_log_restrictedCount_le_of_lowerDensity`, `Papers.arxiv_2104_02692.exists_lowerDensity_liminf_gt`, `Papers.arxiv_2104_02692.exists_lowerDensity_liminf_gt_one` |
| Lemma (``, l. 285) | `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.exists_le_log_restrictedCount_insert_one_Icc` |
| Claim (``, l. 363) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.restrictedCount_le_pow_ncard` |
| Lemma (``, l. 378) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.choose_le_factorial_mul_exactPartsCount`, `Papers.arxiv_2104_02692.factorial_mul_exactPartsCount_le_choose` |
| Lemma (``, l. 392) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.restrictedCount_Icc_one_eq_exactPartsCount` |
| Lemma (``, l. 403) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.restrictedCount_le_restrictedCount_Icc_ncard` |
| Lemma (``, l. 420) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.exists_log_restrictedCount_Icc_sqrt_bounds_uniform`, `Papers.arxiv_2104_02692.exists_log_restrictedCount_Icc_sqrt_bounds` |
| Lemma (``, l. 451) | `PaperLib.Combinatorics.Partition.Restricted`, `Papers.arxiv_2104_02692.LowerBoundBridge` | `Papers.arxiv_2104_02692.exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul`, `Papers.arxiv_2104_02692.exists_log_restrictedCount_Icc_ceil_sqrt_sandwich` |
| Lemma (``, l. 616) | `Papers.arxiv_2104_02692.LowerBound` | `Papers.arxiv_2104_02692.exists_log_restrictedCount_mul_ncard_le_uniform`, `Papers.arxiv_2104_02692.exists_restrictedCount_le_exp_of_ncard_eq` |
| Lemma (``, l. 677) | `Papers.arxiv_2104_02692.PigeonholeBound` | `Papers.arxiv_2104_02692.pigeonhole_counterexample_card_one`, `Papers.arxiv_2104_02692.pigeonhole_counterexample_vanishing_density`, `Papers.arxiv_2104_02692.exists_restrictedCount_pigeonhole_lower_bound`, `Papers.arxiv_2104_02692.exists_tendsto_zero_pigeonhole_lower_bound` |
| Lemma (``, l. 707) | `Papers.arxiv_2104_02692.UpperBound` | `Papers.arxiv_2104_02692.restrictedCount_tail_Icc_le_exp` |

## Formalization Notes

1. **Cardinality and uniform positive-density hypotheses in ``**
   (`main.tex:677`, `arXiv:2104.02692v1`):
   - The unguarded statement assumes only $m \ge 1$ and $A \subseteq [m]$ with $\beta = |A| / m$.
     When $|A| = 1$ (e.g., $m = 2$, $A = \{2\}$), the target interval $[\beta^2 m^2 / 4, \beta (1 - \beta / 4) m^2] = [1 / 4, 7 / 4]$ contains only $n = 1$, for which $p_{\{2\}}(1) = 0$
     (`Papers.arxiv_2104_02692.pigeonhole_counterexample_card_one`).
   - Even when $2 \le |A|$, if $\beta = |A| / m \to 0$ (e.g., geometric base-$(s + 1)$ subsets of
     $\{1, \dots, m\}$ with $p_A(n) \le 1$), no single remainder function $r : \mathbb{N} \to \mathbb{R}$
     with $r(n) \to 0$ can satisfy $(2 \log 2 - r(n)) \sqrt{\beta n / (1 - \beta / 4)} \le \log p_A(n)$
     uniformly (`Papers.arxiv_2104_02692.pigeonhole_counterexample_vanishing_density`).
   - `Papers.arxiv_2104_02692.exists_restrictedCount_pigeonhole_lower_bound` proves the sharp
     non-asymptotic inequality
     $2 \log 2 \sqrt{\frac{\beta n}{1 - \beta / 4}} - \log\bigl(16 (|A| + 1)^2 m^2\bigr) \le \log p_A(n)$
     with $1 \le p_A(n)$ for every $m \ge 1$ and $A \subseteq \{1, \dots, m\}$ with $|A| \ge 2$, and
     `Papers.arxiv_2104_02692.exists_tendsto_zero_pigeonhole_lower_bound` proves the $o_n(1)$
     statement whenever $\beta = |A| / m \ge \beta_0 > 0$. Downstream ``
     (`Papers.arxiv_2104_02692.le_limsup_log_restrictedCount_of_upperNaturalDensity` and
     `Papers.arxiv_2104_02692.exact_limit_theorem_upperDensity`) requires no added hypotheses
     because $\overline{d}(A) = \beta > 0$ ensures $|A \cap [m_i]| / m_i \ge \beta / 2 > 0$ and
     $|A \cap [m_i]| \ge 2$ eventually along the density-attaining subsequence.
