# Political Districting without Geography (`arXiv:2108.06381v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerdus Benadè, Nam Ho-Nguyen, and J. N. Hooker, *Political districting
without geography* (`arXiv:2108.06381v2`, 2021).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing Gerdus
Benadè, Nam Ho-Nguyen, and J. N. Hooker, *Political districting without geography*
(`arXiv:2108.06381v2`, `main.tex`).

### 1. Strict-Majority Control Threshold in Proposition 3 (`main.tex`, lines 726–727)

- **Source statement**: *"If the districts have equal population, gerrymandering can yield at least
  as many as $2\beta n - 1$ seats for the minority party when $2n\beta$ is integral and
  $\lfloor 2\beta n \rfloor$ seats otherwise. In particular, the minority party can control the
  legislature if it accounts for more than a quarter of the population."*
- **Note**: In the paper's model, winning a district requires a strict majority
  ($\beta_i > 1/2$, so $\bar{\beta} > 1/2$), which bounds the minority party's seat count above by
  $$
    b_{\max}(n, \beta) =
    \begin{cases}
      \lfloor 2n\beta \rfloor & \text{if } 2n\beta \notin \mathbb{Z}, \\
      2n\beta - 1 & \text{if } 2n\beta \in \mathbb{Z}.
    \end{cases}
  $$
  When $n \ge 2$ is even and $\frac{1}{4} < \beta \le \frac{1}{4} + \frac{1}{2n}$, we have
  $\frac{n}{2} < 2n\beta \le \frac{n}{2} + 1$, so $b_{\max}(n, \beta) = n / 2$: party B achieves
  an exact half-share tie rather than strict majority control ($n - m > n/2$). For example, in
  the paper's illustration with $n = 10$ seats and $\beta = 0.26 > 1/4$ (`main.tex:729`),
  $2n\beta = 5.2$ gives $b_{\max}(10, 0.26) = 5 = n / 2$. Strict majority control
  $b_{\max}(n, \beta) > n / 2$ holds if and only if $2n\beta > \lfloor n/2 \rfloor + 1$
  (equivalently $\beta > \frac{1}{4} + \frac{1}{2n}$ for even $n$ and
  $\beta > \frac{1}{4} + \frac{1}{4n}$ for odd $n$).
- **Formalization**: `Papers.arxiv_2108_06381.gerrymander_strict_majority_iff` proves the exact
  equivalence $b_{\max}(n, \beta) > n / 2 \iff 2n\beta > \lfloor n/2 \rfloor + 1$,
  `gerrymander_half_seats_of_quarter_even` proves $b_{\max}(n, \beta) \ge n / 2$ for even
  $n \ge 2$ and $\beta > 1/4$, and `gerrymander_quarter_tie_counterexample` verifies the
  `n = 10`, $\beta = 0.26$ tie witness.

### 2. Subtraction Order `m - n` vs. `n - m` in Section 6 and Proposition 8 (`main.tex`, lines 1051 and 1066)

- **Source statement**: Line 1051 states *"In general, we can obtain as many as $2(m-n)$ highly
  competitive districts in this fashion"*, and Proposition 8 (line 1066) states *"for any
  $k \le m - n$ there is a districting plan in which $k$ majority-controlled districts and $k$
  minority-controlled districts are competitive..."*, whereas line 1053 states $k \le n - m$.
- **Note**: Because $m$ denotes the number of majority-A seats and $n - m$ denotes the
  number of majority-B seats (with $m \ge n/2$ when $\Delta > 0$ and $\delta' > 0$), $m - n \le 0$
  whenever $m \le n$. In Figure 1 (`n = 10`, `m = 6`), $m - n = -4 < 0$ whereas $n - m = 4$.
  Selecting $k$ distinct majority-A districts and $k$ distinct majority-B districts requires
  $k \le \min\{m, n - m\}$ (which reduces to $k \le n - m$ whenever $m \ge n - m$).
- **Formalization**: `Papers.arxiv_2108_06381.mixedCompetitiveness_exists` states Proposition 8
  with `k ≤ min m (n - m)`, and `mixedCompetitiveness_sub_sign_witness` records the `(n, m) = (10, 6)`
  integer sign check (`(6 : ℤ) - 10 < 0` and `(10 : ℤ) - 6 = 4`).

## Source & Attribution

- **Title**: *Political districting without geography*
- **Author(s)**: Gerdus Benade, Nam Ho-Nguyen, J. N. Hooker
- **Copyright**: Copyright © 2021 Gerdus Benade, Nam Ho-Nguyen, J. N. Hooker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06381 (`arXiv:2108.06381v2`); arXiv physics.soc-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic identities, propositions (`Proposition 1`
through `Proposition 8`), tables (`Table 1` and `Table 2`), figures (`Figure 1`), and numerical
examples from `main.tex` (`arXiv:2108.06381v2`). All declarations
are isolated inside `namespace Papers.arxiv_2108_06381` and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom
axioms.

## Module Structure

- `Papers/arxiv_2108_06381/Basic.lean`: two-party districting plans (`DistrictingPlan`), vote
  shares $\alpha_i, \beta_i$, seat counts $m, n - m$, population totals $p_A, p_B, P$, average
  majority vote shares $\bar{\alpha}, \bar{\beta}$, equal-population condition, proportionality
  ratio $\rho$, voting margin $\Delta$, uniform competitiveness margin $\delta$, and the
  efficiency gap $\Delta_{\mathrm{eff}}$.
- `Papers/arxiv_2108_06381/SeatShareBounds.lean`: Section 2 seat-share identity (`Proposition 1`,
  Eq. (2)), weighted-average equations (Eq. (3)), bounds on $\bar{\alpha}$ and $\bar{\beta}$
  (`Proposition 2`, Eqs. (5)–(6)), and the Section 2 running example.
- `Papers/arxiv_2108_06381/Gerrymandering.lean`: Section 3 packing-and-cracking formulas (Eqs. (7)–(8)),
  ceiling-to-floor identity, maximum minority-party seat count $b_{\max}(n, \beta)$
  (`Proposition 3`), small-$\epsilon$ convergence, and sharp legislature-control thresholds.
- `Papers/arxiv_2108_06381/ProportionalityCompetitiveness.lean`: Section 4 trade-off between
  uniform district competitiveness $\delta$ and proportionality $\rho$ (`Proposition 4`,
  Eqs. (9)–(10)), monotonicity, boundary behavior, and Section 4 running examples.
- `Papers/arxiv_2108_06381/EfficiencyGap.lean`: Section 5 general-population efficiency-gap
  formula (`Proposition 5`), non-geographical minimization (`Proposition 6`, Eqs. (11)–(12)),
  equal-population rounding formula (Eq. (13)), and simultaneous failure of proportionality and
  competitiveness (`Proposition 7` and `Table 2`).
- `Papers/arxiv_2108_06381/MixedCompetitiveness.lean`: Section 6 mixed-margin cancellation
  identity, voter-redistribution construction (`Proposition 8`, Eq. (14)), and `Figure 1`
  redistribution invariance.
