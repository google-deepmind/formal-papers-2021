# Formalization of *Derivatives and Integrals of Polynomials Associated with Integer Partitions* (`arXiv:2108.00943`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `Partition_polynomials.tex` (Madeline Locus Dawsey,
Tyler Russell, and Dannie Urban, *Derivatives and Integrals of Polynomials Associated with Integer
Partitions*, `arXiv:2108.00943`, *Journal of Integer Sequences*, Vol. 25 (2022), Article 22.5.1).

Only compiled LaTeX strictly preceding `\end{document}` is considered.

---

### Statement and Proof Discrepancies (with Counterexamples and Adjusted formulations)

#### 1. Section 6, line 556: Extra-Part Term in $\mathrm{Avg}(n, 2)$ for Even $n$

1. **Source location (`Partition_polynomials.tex`, Section 6, line 556)**:
   $$\mathrm{Avg}(n, 2) = \int_{0}^{1} \hat{f}_{\lambda_2^{\text{even}}}(x)\,dx
     = \frac{1}{2 \cdot \lfloor n/2 \rfloor} \left(\frac{1}{2} + \frac{1}{3} + \cdots + \frac{1}{n} + \frac{1}{n/2}\right)
     = \frac{1}{2 \cdot \lfloor n/2 \rfloor} \left(H_n - 1 + \frac{2}{n}\right).$$
2. **Mathematical explanation of the discrepancy**:
   - In the combined partition $\lambda_2^{\mathrm{even}}$ of all $2$-part partitions of an even
     integer $n \ge 2$, the parts $\{1, 2, \dots, n - 1\}$ each occur with multiplicity $1$ except
     for $n / 2$, which occurs with multiplicity $2$ (from $n = (n/2) + (n/2)$).
   - Integrating the monomial $x^{n/2}$ over $[0, 1]$ gives $\frac{1}{n/2 + 1} = \frac{2}{n + 2}$,
     rather than $\frac{1}{n/2} = \frac{2}{n}$.
3. **Compiling Lean counterexample (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - `Papers.arxiv_2108_00943.not_avgNormIntegral_two_even_printed_eq` verifies on the canonical partition
     averages at $n = 2$ ($\mathrm{Avg}(2, 2) = 1/2 \ne 3/4$) and $n = 4$
     ($\mathrm{Avg}(4, 2) = 17/48 \ne 19/48$) that the printed $\frac{2}{n}$ formula fails.
4. **Amended statement (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - `Papers.arxiv_2108_00943.avgNormIntegral_two_even` proves for every even $n \ge 2$:
     $$\mathrm{Avg}(n, 2) = \frac{H_n - 1 + \frac{2}{n + 2}}{2 \lfloor n / 2 \rfloor}.$$

#### 2. Section 1, Theorem `\ref{avg1}` (line 136) and Section 6 (line 562): Boundary Case $n = 1$

1. **Source location (`Partition_polynomials.tex`, lines 135–137 and 558–562)**:
   - Line 136: `Let $n \in \mathbb{N}$. Then $\mathrm{Avg}(n, 1) \leq \mathrm{Avg}(n, 2)$.`
   - Line 562: `One can check by hand that the result also holds for $n < 4$.`
2. **Mathematical explanation of the discrepancy**:
   - For $n = 1$ (and $n = 0$), there exist no partitions of $n$ into $\ell = 2$ parts
     (`exactPartsFinset 1 2 = ∅`), so $\mathrm{Avg}(1, 2)$ is an empty average (`0 / 0 = 0` under
     real division), whereas $\mathrm{Avg}(1, 1) = \int_0^1 x\,dx = \frac{1}{2}$.
   - For all $n \ge 2$, partitions of $n$ into $2$ parts exist and $\mathrm{Avg}(n, 1) \le \mathrm{Avg}(n, 2)$ holds unconditionally.
3. **Compiling Lean counterexample (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - `Papers.arxiv_2108_00943.not_avgNormIntegral_one_le_two_at_one` proves
     `¬(avgNormIntegral 1 1 ≤ avgNormIntegral 1 2)`.
4. **Amended statement (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - `Papers.arxiv_2108_00943.avgNormIntegral_one_le_two` proves `avgNormIntegral n 1 ≤ avgNormIntegral n 2`
     for all $n \ge 2$ (verifying $n = 2, 3$ explicitly and $n \ge 4$ uniformly from
     `avgNormIntegral_two_odd` and `avgNormIntegral_two_even`).

#### 3. Section 6, lines 579–581: Reversed Integral Lower Bound in the Proof of Theorem `\ref{avg2}`

1. **Source location (`Partition_polynomials.tex`, Section 6, lines 577–581)**:
   - With $g(x) = \frac{n}{2} - 1 - \frac{n/2}{n - 2} x$ on $[0, n - 2]$, the proof writes:
     $$\mathrm{Avg}(n, 3) = \int_0^1 \hat{f}_{\lambda_3}(x)\,dx
       \ge \frac{1}{\ell(\lambda_3)} \int_0^{n-2} \frac{g(x)}{x + 1}\,dx.$$
2. **Mathematical explanation of the discrepancy**:
   - Although $g(i) \le \frac{n - i}{2} - 1 \le \lfloor \frac{n - i}{2} \rfloor \le m_i(\lambda_3)$
     for integers $1 \le i \le n - 2$, the function $x \mapsto \frac{g(x)}{x + 1}$ is strictly
     decreasing on $[0, n - 2]$. Consequently, the right-endpoint Riemann sum
     $\sum_{i=1}^{n-2} \frac{g(i)}{i + 1}$ is strictly smaller than
     $\int_0^{n-2} \frac{g(x)}{x + 1}\,dx$ by roughly $\int_0^1 \frac{n/2}{x + 1}\,dx \approx \frac{n}{2}\ln 2$.
   - For all sufficiently large $n$ (in fact already at $n = 50$), even the full numerator
     $\sum_{i=1}^{n-2} \frac{m_i(\lambda_3)}{i + 1} = \ell(\lambda_3)\,\mathrm{Avg}(n, 3)$ lies
     strictly below $\int_0^{n-2} \frac{g(x)}{x + 1}\,dx$ (for $n = 50$, the exact sum is
     $\approx 66.59 < 70.43 \approx \int_0^{48} \frac{g(x)}{x + 1}\,dx$).
3. **Compiling Lean counterexamples (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - `Papers.arxiv_2108_00943.not_sum_lb_ge_integral_g_div_at_50` proves that at $n = 50$,
     $\sum_{i=1}^{48} \frac{\lfloor (50 - i)/2 \rfloor}{i + 1} < \int_0^{48} \frac{g(x)}{x + 1}\,dx$.
   - `Papers.arxiv_2108_00943.not_avgNormIntegral_three_ge_printed_bound_at_50` proves directly on
     `avgNormIntegral 50 3` that $\mathrm{Avg}(50, 3) < \frac{1}{3 p_3(50)} \int_0^{48} \frac{g(x)}{x + 1}\,dx$.
4. **Amended proof and theorem (`Papers/arxiv_2108_00943/Averages.lean`)**:
   - Theorem `\ref{avg2}` itself remains true: summing the valid pointwise inequality
     $\frac{\lfloor (n - i)/2 \rfloor}{i + 1} \ge \frac{n}{2(i + 1)} - \frac{1}{2}$ over
     $1 \le i \le n - 2$ via $H_{n-1} \ge \ln n$ gives the clean lower bound
     $\mathrm{Avg}(n, 3) \ge \frac{2 \ln n - 4}{n + 2}$ (`Papers.arxiv_2108_00943.le_avgNormIntegral_three`),
     yielding `avgNormIntegral n 2 ≤ avgNormIntegral n 3` for all $n \ge 1000$
     (`Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_of_ge`, `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_eventually`).

---

### Typographical and Formalization Notes

- **Section 4, Proposition `\ref{prop2.2}` (line 340)**: The text prints
  `$\hat{f}_\lambda(0) = 0$ and $f_\lambda(1) = 1$` instead of `$\hat{f}_\lambda(1) = 1$`. In
  general $f_\lambda(1) = \ell(\lambda)$ (`Papers.arxiv_2108_00943.eval_partitionPoly_one`), refuted as a
  universal identity at $\lambda = \langle 1^2 \rangle$ in
  `Papers.arxiv_2108_00943.not_eval_partitionPoly_one_eq_one`, while $\hat{f}_\lambda(1) = 1$ holds for
  every positive-size partition (`Papers.arxiv_2108_00943.eval_normPartitionPoly_one`).
- **Section 5, Lemmas `\ref{lemma_edge_50}` and `\ref{lemma_edge_0}` (lines 465, 481)**: The
  explicit sequences $\alpha_s = \langle 1^1, s^{s-1} \rangle$ and
  $\beta_s = \langle 1^{s-1}, s^1 \rangle$ require $s \ge 2$ so that the exponents $s - 1$ are
  positive and the largest part is $s > 1$ (indexed by $s + 2$ in `Papers.arxiv_2108_00943.alphaSeq` and
  `Papers.arxiv_2108_00943.betaSeq`).
- **Section 5, Theorem `\ref{main_lemma}` (lines 498–523)**: Starting from $\alpha_1 = \alpha$,
  $\beta_1 = \beta$, and $\delta_1 = \alpha_1 \oplus \beta_1$, the inductive lengths at step $r$
  are $\ell(\alpha_{r+1}) = \ell(\beta_{r+1}) = 2^r \ell(\alpha)$ rather than $2^{r+1}\ell(\alpha)$,
  and the interval width at step $s \ge 1$ is $(b - a) / 2^{s-1}$ rather than $(b - a) / 2^s$,
  which still converges to $0$ as $s \to \infty$ (`Papers.arxiv_2108_00943.exists_seq_tendsto_integral_of_lt`).
- **Section 2, Theorem `\ref{derivativethm}` (line 90)**: Evaluating the recursive formula
  pointwise requires $x \neq 0$ because of negative powers $x^{j - d}$ (`eval_iterate_derivative_partitionPoly`,
  with the $x = 0$ boundary verified in `not_eval_iterate_derivative_partitionPoly_eq_at_zero`); the
  Laurent-polynomial and cleared-denominator polynomial identities (`toLaurent_iterate_derivative_partitionPoly`,
  `X_pow_mul_iterate_derivative_partitionPoly`) hold unconditionally over any commutative ring.

## Source & Attribution

- **Title**: *Derivatives and Integrals of Polynomials Associated with Integer Partitions*
- **Author(s)**: Madeline Locus Dawsey, Tyler Russell, and Dannie Urban
- **Copyright**: Copyright © 2021 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2108.00943> (`arXiv:2108.00943v2`; staged LaTeX source in
  `Partition_polynomials.tex`, with `SOURCE_LICENSE.txt` recording
  publication date `2021-08-02` and journal *Journal of Integer Sequences*, Vol. 25 (2022),
  Article 22.5.1; no separate `arxiv_metadata.json` version pin `vN` is bundled in the staged
  source directory)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2108_00943.lean`,
  `Papers/arxiv_2108_00943/*.lean`, `Papers/arxiv_2108_00943/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and verifying the
  definitions, examples, theorems, propositions, lemmas, corollaries, open questions, and
  monotonicity conjecture of the preprint in Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every compiled theorem, proposition, lemma, corollary, explicit example,
  open question, and conjecture in `Partition_polynomials.tex`
  (Sections 1–6, stopping strictly at `\end{document}`). The external figure file `figure1`
  referenced on line 104 is not present in the staged source directory and serves only to
  illustrate Proposition 2.2, whose mathematical properties are formalized directly.
- **Discrepancies and repairs**: Three compiled-source statement/proof discrepancies (Section 6
  even-`n` formula for $\mathrm{Avg}(n, 2)$, the $n = 1$ boundary of Theorem `\ref{avg1}`, and the
  Riemann-sum inequality in the proof of Theorem `\ref{avg2}`) together with minor typographical
  notes are documented in `## Formalization Notes` with compiling Lean counterexamples and repaired
  theorems.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Sections 1, 3, 4 | Partition sum `oplus`, `IsNonTrivial`, `supernorm`, `partitionPoly`, `normPartitionPoly`, `normPartitionPolyFun`, `moment`, and non-vacuity witness | [`Defs.lean`](Papers/arxiv_2108_00943/Defs.lean) |
| Sections 1, 2, 3 | Higher-derivative Stirling recursion (`derivativethm`), `x = 1` evaluations, Example `\ref{example}`, Question `\ref{question2}`, pigeonhole obstruction, derivative partition sequence | [`Derivatives.lean`](Papers/arxiv_2108_00943/Derivatives.lean) |
| Sections 1, 4, 5 | Normalized-polynomial bounds and fixed points (`prop2.2`, `prop2.3`), integral formula (`integral_formula`), interval bounds (`inequal`), sum formulas (`addition_formula`, `cor1`, `cor2`), `alphaSeq`/`betaSeq`, binary search (`main_lemma`), density in `[0, 1/2]` (`main_result`) | [`Integrals.lean`](Papers/arxiv_2108_00943/Integrals.lean) |
| Sections 1, 6 | Fixed-length average integral `avgNormIntegral`, combined partition `sumExactParts`, Conjecture `\ref{conj}` (`AvgIntegralMonotone`) + small-`n` check, exact formulas and comparison for `ℓ = 1, 2` (`avg1`), asymptotic comparison `Avg(n, 2) ≤ Avg(n, 3)` (`avg2`) | [`Averages.lean`](Papers/arxiv_2108_00943/Averages.lean) |
| Umbrella | Public re-export of all paper modules | [`../arxiv-2108.00943.lean`](Papers/arxiv_2108_00943/) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2108_00943'
```
