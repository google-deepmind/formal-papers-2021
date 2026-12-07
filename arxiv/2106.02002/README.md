# Factorials and Powers, a Minimality Result

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David E. Radford, *"Factorials and powers, a minimality result"* (`arXiv:2106.02002`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical slips encountered while formalizing the compiled LaTeX source `main.tex` of David E. Radford, *"Factorials and powers, a minimality result"* (`arXiv:2106.02002`, submitted 2021-06-03). None of these discrepancies affects the truth of any numbered lemma, proposition, theorem, or corollary in the paper; all main results hold unconditionally under standard Lean axioms.

### 1. Cross-comparison of Robbins derivative rates (``, Section 1, line 127)

- **Compiled source statement**: Line 127 displays
  $$r(y) < \ell(x) \quad \text{for all } y > x$$
  (for $x > 0$), where
  $$\ell(x) = \frac{\ln \pi}{2 x^2} + \frac{24 x + 1}{(12 x + 1)^2 x^2}, \qquad r(x) = \frac{\ln \pi}{2 x^2} + \frac{1}{6 x^3}.$$
- **Note**: For every $x > 0$, one has $\ell(x) < r(x)$ (`robbinsLowerRate_lt_robbinsUpperRate`), and $r$ is continuous on $(0, \infty)$. Consequently, for every $x > 0$, there exist points $y > x$ sufficiently close to $x$ at which the reverse strict inequality $\ell(x) < r(y)$ holds.
- **Formal counterexamples** (in [`RobbinsFunctions.lean`](Papers/arxiv_2106_02002/RobbinsFunctions.lean)):
  - Concrete witness at $x = 1$, $y = 101 / 100$: `Papers.arxiv_2106_02002.robbinsLowerRate_one_lt_robbinsUpperRate_one_add_hundredth` proves $\ell(1) < r(101 / 100)$.
  - Universal existence of counterexamples for every $x > 0$: `Papers.arxiv_2106_02002.exists_gt_robbinsLowerRate_lt_robbinsUpperRate` proves $\forall x > 0,\, \exists y > x,\, \ell(x) < r(y)$.
- **Amended statement & downstream impact**: Under the shift condition $y \ge x + 1 / 24$ matching the companion display `` (line 113), the inequality $r(y) < \ell(x)$ holds for all $x > 0$ (`Papers.arxiv_2106_02002.robbinsUpperRate_lt_robbinsLowerRate`). Display `` is not used elsewhere in the paper.

### 2. Upper bound $\textsl{a}_s(n) < 1$ for small integers (``, Section 3, lines 350–353)

- **Compiled source statement**: Lines 350–353 state that
  $$\textsl{a}_s(n) < 1 \quad \text{for all } n \ge 1,$$
  where $\textsl{a}_s(x) = (T'(x) - 1) x = P(x)(x + 1 - \ln x) - x$, remarking that it holds for $n \ge 7$ by `` ($x \ge 6.7537$) and claiming that $\textsl{a}_s(1), \dots, \textsl{a}_s(6) < 1$ by direct computation. (Line 345 also omits the trailing term $- x$ when recalling ``.)
- **Note**: Direct evaluation gives $\textsl{a}_s(1) = 1$ and $\textsl{a}_s(n) > 1$ for $n \in \{2, 3, 4, 5, 6\}$ (approximately $1.2624, 1.1845, 1.1106, 1.0578, 1.0207$, respectively). Among positive integers $n \ge 1$, the strict inequality $\textsl{a}_s(n) < 1$ holds if and only if $n \ge 7$.
- **Formal counterexamples** (in [`SelfRootDifferences.lean`](Papers/arxiv_2106_02002/SelfRootDifferences.lean)):
  - `Papers.arxiv_2106_02002.selfRootDiffCoeff_one`: $\textsl{a}_s(1) = 1$.
  - `Papers.arxiv_2106_02002.one_lt_selfRootDiffCoeff_of_two_le_le_six` (with individual witnesses `one_lt_selfRootDiffCoeff_two` through `one_lt_selfRootDiffCoeff_six`): $1 < \textsl{a}_s(n)$ for every $n \in \{2, 3, 4, 5, 6\}$.
  - `Papers.arxiv_2106_02002.selfRootDiffCoeff_natCast_lt_one_iff`: for $n \ge 1$, $\textsl{a}_s(n) < 1 \iff 7 \le n$.
- **Amended statement & downstream impact**: The discrete upper estimate actually invoked in Sections 4 and 5 (to bound $s_{2n} + s_{2n+1}$ on line 377 and to verify condition `(s.2)` with $a = 1$ on line 492), namely
  $$s_n < 1 + \frac{1}{n} \quad \text{for all } n \ge 1,$$
  holds unconditionally for every integer $n \ge 1$: for $n \ge 7$ it follows from Theorem 1(c) together with $\textsl{a}_s(n) < 1$ (`selfRootDiffCoeff_lt_one_of_seven_le`), and for $n \in \{1, 2, 3, 4, 5, 6\}$ it is verified directly via exact rational power comparisons (`Papers.arxiv_2106_02002.selfRootDiff_lt_one_add_inv`).

### 3. Minor proof-step and typographical notes

The following minor slips in intermediate proof lines do not affect any stated lemma, proposition, theorem, or corollary and are handled directly in the formal proofs:

- **Section 1, line 202**: In the sketch for the first inequality of Proposition 1 (``), the prose writes `$G'(x)$ is strictly decreasing on $[x_0, \infty)$ and is strictly increasing on $(e, x_0]$` where the monotonicity refers to $G(x)$ rather than $G'(x)$.
- **Section 3, line 345**: The recalled expression writes $\textsl{a}_s(x) = P(x)(x + 1 - \ln x)$ instead of $P(x)(x + 1 - \ln x) - x$ (correctly stated in ``, line 282).
- **Section 5, lines 410, 430, 458, 464, and 501**:
  - Line 430 prints $T_n < \nu_\ell$ for $T_n < \nu_n$.
  - Three intermediate strict inequalities in proof calculations admit equality in boundary cases: $n + \sigma_{n+1} \le T_{n+1}$ (line 410, equality when $T_{n+1} \in \mathbb{Z}$), $d_{n+1} - d_n < a / n - (\sigma_{n+1} - \sigma_n) \le a / n$ (line 458, equality on the second step when $\sigma_{n+1} = \sigma_n$), and $\sum_{i=1}^{r-1} a / (n + i) + a / n \le r a / n$ (line 464, equality when $r = 1$). In each case, the non-strict inequality suffices for the strict conclusion.
  - Proposition 4 (``, line 501) lists hypothesis `(s.2)` in its statement although the proof uses only $T_1 \ge 1$ and `(s.1)`; our formalization (`bounds_of_card_image_sigmaSeq_eq_two` and its component lemmas in [`SigmaSequence.lean`](Papers/arxiv_2106_02002/SigmaSequence.lean)) omits the unused hypothesis `(s.2)`, strictly generalizing the source statement.

## Source & Attribution

- **Title**: *Factorials and powers, a minimality result*
- **Author(s)**: David E. Radford
- **Copyright**: Copyright © 2021 David E. Radford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02002 (`arXiv:2106.02002v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, numerical enclosure, table entry, and asymptotic limit in `main.tex` (`arXiv:2106.02002`) is formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. In particular, Theorem 2 (``), cited from a companion preprint in the source, is proved directly from the properties of the real Gamma and polygamma functions via `PaperLib.Analysis.SpecialFunctions.Polygamma`, `PaperLib.Analysis.SpecialFunctions.StirlingBinet`, and `TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma`.

Two display inequalities in the source preprint require minor hypothesis adjustments (recorded with compiling counterexamples and amended statements in `## Formalization Notes`); neither affects any of the paper's numbered lemmas, propositions, theorems, or corollaries.

## Module Overview

All public declarations live inside `namespace Papers.arxiv_2106_02002` and are re-exported by [`Papers/arxiv_2106_02002.lean`](Papers/arxiv_2106_02002/).

| Module | Paper Section | Key Results Formalized |
|:--- |:--- |:--- |
| [`RobbinsFunctions.lean`](Papers/arxiv_2106_02002/RobbinsFunctions.lean) | Section 1 (``) | Robbins bounds (``, ``), $L, R, P, T, \ell, r, p$, derivatives $T', T''$, concavity of $T$, Lemma 1 (``), Proposition 1 (``) with sharpness witnesses and stationary-point enclosures, repaired Eq. (``) + counterexamples. |
| [`AsymptoticCoefficients.lean`](Papers/arxiv_2106_02002/AsymptoticCoefficients.lean) | Section 2 (``, part 1) | Asymptotic coefficient $a_F(x) = (F(x) - 1) x$, exponential rational family (``, ``, ``), Proposition 2 (``), enclosures for $(\ln \pi) / 2$ and $R(1), R(10), R(100)$, Corollary 1 (``), and analysis of $a_P(x)$. |
| [`SelfRootDiffCoeff.lean`](Papers/arxiv_2106_02002/SelfRootDiffCoeff.lean) | Section 2 (``, part 2) | Analysis of $\textsl{a}_s(x) = a_{T'}(x)$ (``, ``), inflection function $K(y)$ with enclosure $45.8750 < x_0 < 45.8751$, unique stationary minimum $z \in (25.8679, 25.8680)$, enclosures at $25.8679, 25.8680, 26$, and global lower bound $0.9114 < \textsl{a}_s(x)$. |
| [`SelfRootDifferences.lean`](Papers/arxiv_2106_02002/SelfRootDifferences.lean) | Section 3 (``) & Section 4 (``, lines 373–386) | Differences $s_n = (n + 1)\sqrt[n+1]{n + 1} - n\sqrt[n]{n}$, limits $\textsl{a}_s'(x) \to 0$ and $\textsl{a}_s(x) \to 1$, Eq. (``), Theorem 1 (``), Eq. (``), repaired Eq. (``) for $n \ge 7$ with disproofs for $1 \le n \le 6$, global bound $s_n < 1 + 1 / n$, and Robbins upper estimates culminating in $S_n < 1 + 1.1 / n$ (``, ``, ``). |
| [`GammaRoot.lean`](Papers/arxiv_2106_02002/GammaRoot.lean) | Section 4 (``, lines 357–373) | Gamma-root function $G(x) = \Gamma(x + 1)^{1/x}$, strict concavity $G''(x) < 0$ on $[1, \infty)$, asymptotics of $A(x) = e G'(x)$ and $\textsl{a}_S(x) = (A(x) - 1) x$, and unconditional proof of Theorem 2 (``). |
| [`SigmaSequence.lean`](Papers/arxiv_2106_02002/SigmaSequence.lean) | Section 5 (``, general theory) | Offset sequence $\sigma_n$, $\nu_n = n + \sigma_n$, fractional part $d_n$, last-index sequence $n_i$, Lemma 2 (``), Lemma 3 (``), Proposition 3 (``), Corollary 2 (``), Eq. (``), and Proposition 4 (``). |
| [`SigmaSpecializations.lean`](Papers/arxiv_2106_02002/SigmaSpecializations.lean) | Section 5 (``, specializations) | Corollaries 3 and 4 (``, ``), explicit initial values ($\sigma_1, \dots, \sigma_{16}$ for $n\sqrt[n]{n}$ and $\sigma_1, \dots, \sigma_{55}$ for $e\sqrt[n]{n!}$), unboundedness of $\sigma_n$, and jump-index lower bounds $n_i \ge 2^i$ and $n_i \ge 2 (5 / 3)^{i - 1} + 1$. |
| [`FactorialPowerBasics.lean`](Papers/arxiv_2106_02002/FactorialPowerBasics.lean) | Section 6 (``, foundations & tables) | Minimal integer $n_a$ (`minFactGePow`), Lemma 4 (``), monotonicity, surjectivity, and divergence of $n_a$, classical $e$-approximations $\epsilon_n, \delta_n$ (``, ``), limits (``, ``, ``), small-$a$ case $1 < a \le 3 / e$, exact table of $\sigma_{10^k}$ ($1 \le k \le 12$), and $n = 10^{12}$ enclosures. |
| [`FactorialsAndPowers.lean`](Papers/arxiv_2106_02002/FactorialsAndPowers.lean) | Section 6 (``, main theorem) | Theorem 3 (``: `minFactGePow_classification` and branch lemmas), concrete witnesses realizing all five subcases ($n = 4, 5, 6, 10, 55$), and the closing interval-covering theorem (`Ioc_div_exp_subset_factorialRoot_Ioc`). |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_02002'
lake exe axioms --module 'Papers.arxiv_2106_02002'
```
